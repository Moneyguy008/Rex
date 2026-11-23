#!/usr/bin/env node
/*
 * rex bridge — static file server + WebSocket relay.
 *
 * Two kinds of client connect here:
 *   role "roblox"  — the in-game Lua client (rex_ws.lua). Exactly one.
 *   role "browser" — the explorer UI (index.html). Any number.
 *
 * Browser messages are forwarded to the Roblox client; Roblox messages are
 * broadcast to every browser. The relay does not interpret the payloads
 * beyond reading `role` from the first message.
 *
 * RFC 6455 is implemented inline so this has zero dependencies — no
 * `npm install`, nothing to vendor. Node ships a WebSocket *client* but
 * still has no server, hence the ~150 lines of framing below.
 *
 * LOCALHOST ONLY. It binds 127.0.0.1 deliberately: the traffic is your full
 * instance tree and decompiled source, and it should never leave the machine.
 *
 *   node server.js [port]
 */

'use strict';

const http = require('http');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');

const PORT = Number(process.argv[2] || 8347);
const HOST = '127.0.0.1';
const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const MAX_FRAME = 64 * 1024 * 1024; // refuse absurd payloads outright

// ---------------------------------------------------------------- framing

/** Build a server->client frame. Server frames are never masked. */
function frame(opcode, payload) {
    const len = payload.length;
    let header;
    if (len < 126) {
        header = Buffer.alloc(2);
        header[1] = len;
    } else if (len < 65536) {
        header = Buffer.alloc(4);
        header[1] = 126;
        header.writeUInt16BE(len, 2);
    } else {
        header = Buffer.alloc(10);
        header[1] = 127;
        header.writeBigUInt64BE(BigInt(len), 2);
    }
    header[0] = 0x80 | opcode; // FIN + opcode
    return Buffer.concat([header, payload]);
}

/**
 * Feed a TCP chunk into a per-socket parser. TCP is a stream, so a frame can
 * arrive split across chunks or several frames can arrive in one — both are
 * handled by buffering and re-parsing from the top.
 */
function feed(state, chunk, handlers) {
    state.buf = state.buf.length ? Buffer.concat([state.buf, chunk]) : chunk;

    for (;;) {
        const b = state.buf;
        if (b.length < 2) return;

        const fin = (b[0] & 0x80) !== 0;
        const opcode = b[0] & 0x0f;
        const masked = (b[1] & 0x80) !== 0;
        let len = b[1] & 0x7f;
        let off = 2;

        if (len === 126) {
            if (b.length < off + 2) return;
            len = b.readUInt16BE(off);
            off += 2;
        } else if (len === 127) {
            if (b.length < off + 8) return;
            const big = b.readBigUInt64BE(off);
            if (big > BigInt(MAX_FRAME)) return handlers.fail('frame too large');
            len = Number(big);
            off += 8;
        }
        if (len > MAX_FRAME) return handlers.fail('frame too large');

        let mask = null;
        if (masked) {
            if (b.length < off + 4) return;
            mask = b.subarray(off, off + 4);
            off += 4;
        }
        if (b.length < off + len) return; // incomplete, wait for more

        let payload = b.subarray(off, off + len);
        if (masked) {
            const out = Buffer.allocUnsafe(len);
            for (let i = 0; i < len; i++) out[i] = payload[i] ^ mask[i & 3];
            payload = out;
        }
        state.buf = b.subarray(off + len);

        if (opcode === 0x8) return handlers.close();
        if (opcode === 0x9) { handlers.pong(payload); continue; }
        if (opcode === 0xA) continue; // pong, ignore

        if (opcode === 0x0) {
            // continuation of a fragmented message
            state.frag.push(payload);
        } else {
            state.frag = [payload];
            state.fragOp = opcode;
        }

        if (fin) {
            const full = Buffer.concat(state.frag);
            state.frag = [];
            if (state.fragOp === 0x1) handlers.text(full.toString('utf8'));
        }
    }
}

// ------------------------------------------------------------------ relay

let robloxSock = null;
const browsers = new Set();

function send(sock, str) {
    if (!sock || sock.destroyed) return;
    try { sock.write(frame(0x1, Buffer.from(str, 'utf8'))); } catch { /* gone */ }
}

function broadcast(str) {
    for (const b of browsers) send(b, str);
}

/** Tell every browser whether the game client is currently attached. */
function announce() {
    broadcast(JSON.stringify({ op: 'bridge', roblox: !!robloxSock }));
}

function log(...a) { console.log('[bridge]', ...a); }

// ------------------------------------------------------------- http + ws

const INDEX = path.join(__dirname, 'index.html');

const server = http.createServer((req, res) => {
    if (req.url === '/' || req.url.startsWith('/index.html')) {
        fs.readFile(INDEX, (err, data) => {
            if (err) { res.writeHead(500); return res.end('index.html missing'); }
            res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
            res.end(data);
        });
        return;
    }
    res.writeHead(404);
    res.end('not found');
});

server.on('upgrade', (req, sock) => {
    const key = req.headers['sec-websocket-key'];
    if (!key) { sock.destroy(); return; }

    const accept = crypto.createHash('sha1').update(key + GUID).digest('base64');
    sock.write(
        'HTTP/1.1 101 Switching Protocols\r\n' +
        'Upgrade: websocket\r\n' +
        'Connection: Upgrade\r\n' +
        'Sec-WebSocket-Accept: ' + accept + '\r\n\r\n'
    );
    sock.setNoDelay(true);

    const state = { buf: Buffer.alloc(0), frag: [], fragOp: 0, role: null };

    const cleanup = () => {
        if (state.role === 'roblox' && robloxSock === sock) {
            robloxSock = null;
            log('roblox client disconnected');
            announce();
        } else if (state.role === 'browser') {
            browsers.delete(sock);
        }
    };

    const handlers = {
        text: (msg) => {
            // The first message assigns a role; everything after is relayed.
            if (!state.role) {
                let parsed;
                try { parsed = JSON.parse(msg); } catch { return; }
                if (parsed && parsed.op === 'hello') {
                    state.role = parsed.role === 'roblox' ? 'roblox' : 'browser';
                    if (state.role === 'roblox') {
                        // Newest execution wins, but the outgoing client is
                        // told WHY it was dropped. Without that it treats the
                        // close as a network blip, reconnects, and evicts its
                        // replacement — two clients kicking each other on a
                        // 3s cycle forever.
                        if (robloxSock && robloxSock !== sock) {
                            const old = robloxSock;
                            send(old, JSON.stringify({ op: 'replaced' }));
                            setTimeout(() => { try { old.destroy(); } catch {} }, 100);
                            log('replacing previous roblox client');
                        }
                        robloxSock = sock;
                        log('roblox client connected');
                    } else {
                        browsers.add(sock);
                        log('browser connected (' + browsers.size + ')');
                    }
                    announce();
                    return;
                }
                // No hello: assume browser so a stray client still works.
                state.role = 'browser';
                browsers.add(sock);
                announce();
            }

            if (state.role === 'browser') {
                if (!robloxSock) {
                    send(sock, JSON.stringify({ op: 'error', msg: 'roblox client not connected' }));
                    return;
                }
                send(robloxSock, msg);
            } else {
                broadcast(msg);
            }
        },
        pong: (payload) => { try { sock.write(frame(0xA, payload)); } catch {} },
        close: () => { cleanup(); try { sock.end(frame(0x8, Buffer.alloc(0))); } catch {} },
        fail: (why) => { log('protocol error:', why); cleanup(); sock.destroy(); },
    };

    sock.on('data', (chunk) => {
        try { feed(state, chunk, handlers); }
        catch (e) { handlers.fail(e.message); }
    });
    sock.on('close', cleanup);
    sock.on('error', cleanup);
});

const URL = `http://${HOST}:${PORT}`;
const RAW = 'https://raw.githubusercontent.com/Moneyguy008/Rex/main/rex_ws.lua';

/** Open the default browser. Best-effort — a failure here is not fatal. */
function openBrowser(url) {
    const { spawn } = require('child_process');
    const cmd = process.platform === 'win32' ? ['cmd', ['/c', 'start', '', url]]
              : process.platform === 'darwin' ? ['open', [url]]
              : ['xdg-open', [url]];
    try { spawn(cmd[0], cmd[1], { detached: true, stdio: 'ignore' }).unref(); }
    catch { /* user can open it manually */ }
}

server.on('error', (e) => {
    if (e.code === 'EADDRINUSE') {
        console.error(
            `\n  Port ${PORT} is already in use.\n\n` +
            `  Usually that means a rex bridge is already running — check for an\n` +
            `  open terminal, or an orphaned one:\n\n` +
            `    Windows   Get-NetTCPConnection -LocalPort ${PORT} -State Listen\n` +
            `    macOS     lsof -i :${PORT}\n` +
            `    Linux     ss -lptn 'sport = :${PORT}'\n\n` +
            `  Or start on another port:  npx github:Moneyguy008/Rex ${PORT + 1}\n` +
            `  (then change URL at the top of rex_ws.lua to match)\n`
        );
    } else {
        console.error(e.message);
    }
    process.exit(1);
});

server.listen(PORT, HOST, () => {
    console.log(`
  rex bridge running

  1.  UI      ${URL}
  2.  Roblox  paste this into your executor:

      pcall(loadstring(game:HttpGet("${RAW}")))

  The dot in the page header turns green once the game client connects.
  Ctrl+C here to stop.
`);
    if (!process.argv.includes('--no-open')) openBrowser(URL);
});
