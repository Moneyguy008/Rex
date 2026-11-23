# rex

A minimal Roblox instance explorer. The game client is headless Lua; the UI is a
web page. Nothing is rendered inside Roblox.

Browse the instance tree, inspect properties (including non-scriptable ones),
decompile scripts, search the whole DataModel, and run Lua — from a browser tab.

---

## Setup

You need [Node.js](https://nodejs.org) 18 or newer, and an executor with
`WebSocket` support.

**1. Start the bridge**

```bash
npx github:Moneyguy008/Rex
```

This downloads and runs the bridge, then opens the UI in your browser. Leave the
terminal open — closing it stops the bridge.

**2. Run the client in Roblox**

```lua
pcall(loadstring(game:HttpGet("https://raw.githubusercontent.com/Moneyguy008/Rex/main/rex_ws.lua")))
```

The dot in the page header turns green when the game client connects.

### Without npx

```bash
git clone https://github.com/Moneyguy008/Rex
cd Rex
node bridge/server.js
```

Pass a port to use something other than 8347 — `node bridge/server.js 9000` —
and change `URL` at the top of `rex_ws.lua` to match.

---

## Using it

| | |
|---|---|
| Expand / collapse | click the arrow, or double-click the row |
| Select | click a row |
| Search | type and press Enter; `class:Part` matches ClassName |
| Source | select a script, then **Source** or Enter |
| Console | terminal icon, or <kbd>Ctrl</kbd>+<kbd>`</kbd> — <kbd>Ctrl</kbd>+<kbd>Enter</kbd> runs |
| Unload | power icon — stops the client until you execute it again |
| Navigate | arrow keys; <kbd>Ctrl</kbd>+<kbd>F</kbd> focuses search |

Property rows are colour-coded: **blue** pinned, **amber** non-scriptable,
**purple** callbacks. `Color3` values show a swatch.

The tree does not live-update. Everything you see was read when you asked for
it — re-expand a node or hit refresh to re-read. This is deliberate; see below.

---

## Design

The client reads and nothing else. It does not write properties, fire remotes,
hook functions, or modify any game instance.

- **No UI inside Roblox.** No ScreenGui anywhere, not even in `gethui()`.
- **No connections to game objects.** Not one. Live tree updates would need
  `DescendantAdded` plus per-node `ChildAdded`/`AncestryChanged` — thousands of
  connections held open for the session. That is the trade behind the manual
  refresh.
- **No globals.** Nothing is written to `_G`, `getgenv()`, or `shared`.
- **`cloneref()`** on every service and instance before use or storage.
- **No Lua table holds a game instance.** Identity lives in `ObjectValue`s
  inside a Folder that is never parented, so it is not in the DataModel and
  cannot be reached by walking the tree.
- **Services** resolve fresh per access through a metatable that never caches.
- **Silent.** Nothing is printed or warned, and errors on background threads are
  caught rather than left to produce a traceback.

Deliberately not used, though executors provide them: `setscriptable`,
`sethiddenproperty`, `cache.*`, `firesignal`, `fireclickdetector`,
`fireproximityprompt`, `firetouchinterest`, `hookfunction`, `hookmetamethod`,
`saveinstance`.

### The console is the exception

Snippets you run in the console execute with **full executor privileges** —
identical to pasting into your executor. Nothing is sandboxed away. `print` and
`warn` are captured and returned to the browser instead of reaching the Roblox
log, and assignments to undeclared globals land in a throwaway table, but
everything else resolves normally.

The explorer stays read-only. The console is a hole you point yourself.

---

## Security

`server.js` binds `127.0.0.1`, not `0.0.0.0`. The bridge can tell the game
client to execute arbitrary Lua, so anything that can reach it can run code in
your Roblox client. Do not change the binding and do not port-forward it.

---

## Troubleshooting

**Dot stays red.** The bridge is running but the game client never connected.
Check that `WebSocket` exists in your executor:

```lua
print(WebSocket, pcall(WebSocket.connect, "ws://127.0.0.1:8347"))
```

**Port already in use.** A bridge is probably already running — look for another
terminal, or an orphaned process:

```bash
npx github:Moneyguy008/Rex 8348
```

If you change the port, change `URL` at the top of `rex_ws.lua` to match — the
copy on GitHub points at the default, so you will need a local copy to edit.

**Properties show numeric keys.** Your executor's `getproperties` returns an
array of names rather than a `name → value` table. Open an issue.

**Nothing happens when you execute.** The client aborts silently if `WebSocket`
is missing — by design, since an error message would reach the Roblox log where
a game script can read it.

---

## Files

```
rex_ws.lua             game client (headless)
bridge/server.js       relay + static server, no dependencies
bridge/index.html      explorer UI
stealth_explorer.lua   standalone build with an in-game window (needs gethui)
```

`stealth_explorer.lua` is self-contained and needs no bridge, but renders a
window inside Roblox and uses three `UserInputService` connections for dragging
and its hotkey.
