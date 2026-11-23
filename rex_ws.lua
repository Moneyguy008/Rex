--[[==========================================================================
    rex/ws — headless explorer client. UI lives in a browser, not in Roblox.

    Run bridge/server.js first, open http://127.0.0.1:8347, then execute this.

    ------------------------------------------------------------------------
    Why this is the lowest-footprint build

    stealth_explorer.lua still had three things touching the game: a ScreenGui
    in gethui(), and three UserInputService connections — InputChanged and
    InputEnded to follow the cursor while dragging or resizing the window,
    plus InputBegan for the hotkey. This build has none of them.

      * No ScreenGui anywhere — nothing rendered, so nothing a GUI scanner
        could ever find. gethui() isn't even required, which means this runs
        on executors where the windowed build refuses to start.
      * No connections to any game object. Not one. The only signal we touch
        is the WebSocket's own OnMessage, which belongs to the executor.
      * Reads only. No property writes, no remotes, no hooks, no instance
        mutation of any kind.

    Invariants carried over unchanged:
      * Services resolve fresh per access through a no-cache metatable.
      * Nothing is written to _G / getgenv() / shared. Every name is a local.
      * cloneref() on every service and instance before use or storage.
      * No Lua table holds a game instance. Identity lives in ObjectValues
        inside a nil-parented Folder, read back through cloneref().
      * Silent. Nothing is ever printed or warned — LogService.MessageOut is
        readable by an ordinary LocalScript, so console output is a free
        signature. Status is reported to the browser instead.

    Deliberately absent, though the environment offers them: setscriptable,
    sethiddenproperty, cache.*, firesignal, fireclickdetector,
    fireproximityprompt, firetouchinterest, hookfunction, hookmetamethod,
    saveinstance. Each breaks an invariant above, and the fire* family is
    exactly what honeypot bait is built to catch.
==========================================================================]]

--==========================================================================
-- 1. Environment
--==========================================================================

local _cloneref = cloneref or clonereference
local cloneref  = _cloneref or function(o) return o end

local _WebSocket = WebSocket
if not (_WebSocket and _WebSocket.connect) then return end   -- silent abort

local _decompile     = decompile
local _getprops      = getproperties
local _gethidden     = gethiddenproperties
local _getcallback   = getcallbackvalue or getcallbackmember
local _getinstances  = getinstances
local _getbytecode   = getscriptbytecode or dumpbytecode
local _getscripthash = getscripthash
local _getnil        = getnilinstances
local _getscripts    = getscripts
local _getrunning    = getrunningscripts
local _getmodules    = getloadedmodules
local _identify      = identifyexecutor

local Game = cloneref(game)

local URL          = "ws://127.0.0.1:8347"
local SEARCH_CAP   = 500
local SOURCE_CAP   = 400000     -- bytes sent per source response
local RETRY_DELAY  = 3
local RETRY_LIMIT  = 40         -- ~2 minutes, then give up silently

--==========================================================================
-- 2. Services — resolved fresh every access, never cached
--==========================================================================

local Services = setmetatable({}, {
    __mode = "v",
    __newindex = function() end,
    __index = function(_, name)
        local ok, svc = pcall(Game.GetService, Game, name)
        if not ok or not svc then return nil end
        return cloneref(svc)
    end,
})

--==========================================================================
-- 3. Reference pool
--    A nil-parented Folder holding ObjectValues. It is not in the DataModel
--    at all, so it is not reachable by walking the tree. No Lua table holds
--    an instance; ids are integers and resolution goes through cloneref().
--==========================================================================

local refFolder = Instance.new("Folder")     -- deliberately never parented
local refs      = {}                          -- [id] = ObjectValue (our own)
local nextId    = 0

local function refPut(inst)
    nextId = nextId + 1
    local ov = Instance.new("ObjectValue")
    ov.Value = inst
    ov.Parent = refFolder
    refs[nextId] = ov
    return nextId
end

local function refGet(id)
    if id == 0 then return Game end
    local ov = refs[id]
    local v = ov and ov.Value
    if not v then return nil end
    return cloneref(v)
end

--- Drop every reference. The browser sends `reset` on refresh and new search.
local function refReset()
    for id, ov in pairs(refs) do ov:Destroy() end
    table.clear(refs)
    nextId = 0
end

--==========================================================================
-- 4. Value formatting
--==========================================================================

--- Strip bytes that would make JSONEncode fail or render as garbage.
local function scrub(s)
    return (s:gsub("[^\9\10\32-\126]", "."))
end

local function fmt(v)
    local t = typeof(v)
    if t == "Instance" then
        return v.Name .. "  <" .. v.ClassName .. ">"
    elseif t == "string" then
        if #v > 200 then v = v:sub(1, 200) .. "…" end
        return '"' .. scrub(v) .. '"'
    elseif t == "Color3" then
        return ("Color3(%d, %d, %d)"):format(
            math.floor(v.R * 255 + 0.5), math.floor(v.G * 255 + 0.5),
            math.floor(v.B * 255 + 0.5))
    elseif t == "Vector3" then
        return ("%.2f, %.2f, %.2f"):format(v.X, v.Y, v.Z)
    elseif t == "Vector2" then
        return ("%.2f, %.2f"):format(v.X, v.Y)
    elseif t == "CFrame" then
        local p = v.Position
        return ("%.2f, %.2f, %.2f"):format(p.X, p.Y, p.Z)
    elseif t == "UDim2" then
        return ("{%g, %d}, {%g, %d}"):format(
            v.X.Scale, v.X.Offset, v.Y.Scale, v.Y.Offset)
    elseif t == "UDim" then
        return ("{%g, %d}"):format(v.Scale, v.Offset)
    elseif t == "NumberRange" then
        return ("%g .. %g"):format(v.Min, v.Max)
    elseif t == "BrickColor" or t == "EnumItem" then
        return scrub(tostring(v))
    elseif t == "number" then
        return (v % 1 == 0) and tostring(v) or ("%.3f"):format(v)
    elseif t == "function" then
        return "function"
    elseif t == "table" then
        return "table (" .. #v .. ")"
    end
    return scrub(tostring(v))
end

--==========================================================================
-- 5. Property inspection (read-only)
--==========================================================================

local SCRIPT_CLASSES = { LocalScript = true, ModuleScript = true, Script = true }
local CALLBACK_PROPS = { "OnClientInvoke", "OnServerInvoke", "OnInvoke" }
local SKIP_PROPS     = { Source = true }   -- belongs in the source view
local PINNED         = { "Name", "ClassName", "Parent" }

local function rawIndex(o, k) return o[k] end

-- Tags drive colour in the browser: 0 pinned, 1 normal, 2 hidden, 3 callback.
local function readProperties(inst)
    local out, rest, seen = {}, {}, {}

    local function collect(dest, name, value, tag)
        if seen[name] or SKIP_PROPS[name] then return end
        seen[name] = true
        dest[#dest + 1] = { k = scrub(tostring(name)), v = fmt(value), t = tag }
    end

    for i = 1, #PINNED do
        local ok, val = pcall(rawIndex, inst, PINNED[i])
        if ok and val ~= nil then collect(out, PINNED[i], val, 0) end
    end

    -- Real reflection when available; the static list is a lossy fallback.
    local reflected = false
    if _getprops then
        local ok, props = pcall(_getprops, inst)
        if ok and type(props) == "table" then
            reflected = true
            for name, value in pairs(props) do collect(rest, name, value, 1) end
        end
    end
    if not reflected then
        local ok, kids = pcall(rawIndex, inst, "Name")   -- probe liveness
        if ok and kids ~= nil then
            for _, key in ipairs({
                "Anchored","CanCollide","CFrame","Position","Size","Transparency",
                "Color","Material","Visible","Text","Value","Enabled","Health",
                "MaxHealth","WalkSpeed","JumpPower","UserId","SoundId","Volume",
                "Disabled","MeshId","TextureId","BackgroundColor3","ZIndex",
            }) do
                local ok2, val = pcall(rawIndex, inst, key)
                if ok2 and val ~= nil then collect(rest, key, val, 1) end
            end
        end
    end

    -- Non-scriptable properties. We never call setscriptable(), which would
    -- flip a flag on the class and be observable.
    if _gethidden then
        local ok, hidden = pcall(_gethidden, inst)
        if ok and type(hidden) == "table" then
            for name, value in pairs(hidden) do collect(rest, name, value, 2) end
        end
    end

    -- Reading a callback does not invoke it.
    if _getcallback then
        for i = 1, #CALLBACK_PROPS do
            local ok, fn = pcall(_getcallback, inst, CALLBACK_PROPS[i])
            if ok and fn then collect(rest, CALLBACK_PROPS[i], fn, 3) end
        end
    end

    if _getscripthash and SCRIPT_CLASSES[inst.ClassName] then
        local ok, hash = pcall(_getscripthash, inst)
        if ok and type(hash) == "string" then
            collect(rest, "<scripthash>", hash, 2)
        end
    end

    table.sort(rest, function(a, b) return a.k < b.k end)
    table.move(rest, 1, #rest, #out + 1, out)
    return out
end

--==========================================================================
-- 6. Source recovery
--==========================================================================

local function hexDump(bytes, maxBytes)
    local n = math.min(#bytes, maxBytes)
    local lines = {}
    for i = 1, n, 16 do
        local chunk = bytes:sub(i, math.min(i + 15, n))
        local hex = chunk:gsub(".", function(c) return ("%02x "):format(c:byte()) end)
        local ascii = chunk:gsub("[^\32-\126]", ".")
        lines[#lines + 1] = ("%08x  %-48s |%s|"):format(i - 1, hex, ascii)
    end
    if #bytes > n then
        lines[#lines + 1] = ("-- truncated, %d of %d bytes --"):format(n, #bytes)
    end
    return table.concat(lines, "\n")
end

local function recoverSource(inst)
    if not SCRIPT_CLASSES[inst.ClassName] then
        return inst.ClassName .. " is not a script container."
    end

    local ok, res = pcall(rawIndex, inst, "Source")
    if ok and type(res) == "string" and #res > 0 then return res end

    if _decompile then
        local ok2, res2 = pcall(_decompile, inst)
        if ok2 and type(res2) == "string" and #res2 > 0 then return res2 end
    end

    -- A decompiler that chokes on obfuscated bytecode still leaves readable
    -- string constants in a raw dump.
    if _getbytecode then
        local ok3, bc = pcall(_getbytecode, inst)
        if ok3 and type(bc) == "string" and #bc > 0 then
            return "-- decompile failed; raw bytecode follows.\n"
                .. "-- string constants are usually still legible.\n\n"
                .. hexDump(bc, 65536)
        end
    end

    return "could not recover source.\n\ndecompile: "
        .. (_decompile and "available" or "MISSING")
        .. "\nbytecode:  " .. (_getbytecode and "available" or "MISSING")
end

--==========================================================================
-- 7. Wire protocol
--==========================================================================

local socket        -- current WebSocket, or nil
local closed = false -- set once we should stop reconnecting for good.
                     -- Declared here, not in §8, because OPS.replaced below
                     -- assigns it — a later `local` would make that a global.
local teardown       -- assigned in §9; OPS.kill calls it at runtime, so a
                     -- forward declaration is enough.

local function encode(tbl)
    local Http = Services.HttpService
    if not Http then return nil end
    local ok, out = pcall(Http.JSONEncode, Http, tbl)
    return ok and out or nil
end

local function reply(tbl)
    local str = encode(tbl)
    if str and socket then pcall(socket.Send, socket, str) end
end

--- Run `fn` on its own thread with errors caught and reported to the browser.
---
--- A bare task.spawn body is NOT covered by the pcall around the OPS dispatch:
--- it runs later, on a different thread, where an error becomes an unhandled
--- traceback. Tracebacks carry the chunk name and a source line, and on some
--- executors they reach the Roblox log — where LogService.MessageOut makes
--- them readable by any game LocalScript. Silence is the whole point.
local function spawnGuarded(op, fn)
    task.spawn(function()
        local ok, err = pcall(fn)
        if not ok then
            reply({ op = op, err = scrub(tostring(err)) })
        end
    end)
end

--- Serialize one instance as a tree node. Registers it in the ref pool.
local function nodeOf(inst)
    local okKids, kids = pcall(inst.GetChildren, inst)
    return {
        id    = refPut(cloneref(inst)),
        name  = scrub(inst.Name),
        class = scrub(inst.ClassName),
        kids  = okKids and #kids or 0,
    }
end

local function fullName(inst)
    local ok, full = pcall(inst.GetFullName, inst)
    return scrub(ok and full or inst.Name)
end

--- True for anything belonging to us, so we never explore ourselves.
local function isOurs(inst)
    if inst == refFolder then return true end
    local ok, desc = pcall(inst.IsDescendantOf, inst, refFolder)
    return ok and desc
end

local OPS = {}

function OPS.tree(msg)
    local inst = refGet(msg.id or 0)
    if not inst then return reply({ op = "tree", id = msg.id, err = "gone" }) end

    local ok, kids = pcall(inst.GetChildren, inst)
    if not ok then return reply({ op = "tree", id = msg.id, err = "unreadable" }) end

    local nodes = {}
    for i = 1, #kids do
        if not isOurs(kids[i]) then nodes[#nodes + 1] = nodeOf(kids[i]) end
    end
    kids = nil
    reply({ op = "tree", id = msg.id, nodes = nodes })
end

function OPS.props(msg)
    local inst = refGet(msg.id)
    if not inst then return reply({ op = "props", id = msg.id, err = "gone" }) end
    reply({ op = "props", id = msg.id,
            path = fullName(inst), rows = readProperties(inst) })
end

function OPS.source(msg)
    local inst = refGet(msg.id)
    if not inst then return reply({ op = "source", id = msg.id, err = "gone" }) end

    spawnGuarded("source", function()
        local src = recoverSource(inst)
        local truncated = false
        if #src > SOURCE_CAP then
            src = src:sub(1, SOURCE_CAP)
            truncated = true
        end
        reply({ op = "source", id = msg.id, name = scrub(inst.Name),
                text = scrub(src), truncated = truncated })
        src = nil
    end)
end

function OPS.search(msg)
    local needle = tostring(msg.q or ""):lower()
    if needle == "" then return reply({ op = "search", results = {} }) end
    local byClass = msg.byClass == true

    spawnGuarded("search", function()
        -- One temporary strong array, scoped here and dropped before we
        -- return. getinstances() also catches nil-parented objects.
        local ok, all
        if _getinstances then ok, all = pcall(_getinstances) end
        if not ok or type(all) ~= "table" then
            ok, all = pcall(Game.GetDescendants, Game)
        end
        if not ok then return reply({ op = "search", err = "failed" }) end

        local results, scanned = {}, 0
        for i = 1, #all do
            local inst = all[i]
            local gotField, field =
                pcall(rawIndex, inst, byClass and "ClassName" or "Name")
            if gotField and type(field) == "string"
               and field:lower():find(needle, 1, true)
               and not isOurs(inst) then
                results[#results + 1] = {
                    id    = refPut(cloneref(inst)),
                    name  = scrub(inst.Name),
                    class = scrub(inst.ClassName),
                    path  = fullName(inst),
                }
                if #results >= SEARCH_CAP then break end
            end
            scanned = scanned + 1
            if scanned % 3000 == 0 then task.wait() end
        end
        all = nil
        reply({ op = "search", results = results, scanned = scanned,
                capped = #results >= SEARCH_CAP })
    end)
end

local LIST_SOURCES = {
    ["nil"]     = _getnil,
    scripts     = _getscripts,
    running     = _getrunning,
    modules     = _getmodules,
}

function OPS.list(msg)
    local fn = LIST_SOURCES[msg.kind]
    if not fn then
        return reply({ op = "list", kind = msg.kind, err = "unavailable" })
    end

    local ok, items = pcall(fn)
    if not ok or type(items) ~= "table" then
        return reply({ op = "list", kind = msg.kind, err = "failed" })
    end

    local results = {}
    for i = 1, #items do
        local inst = items[i]
        if typeof(inst) == "Instance" and not isOurs(inst) then
            results[#results + 1] = {
                id    = refPut(cloneref(inst)),
                name  = scrub(inst.Name),
                class = scrub(inst.ClassName),
                path  = fullName(inst),
            }
            if #results >= SEARCH_CAP then break end
        end
    end
    items = nil
    reply({ op = "list", kind = msg.kind, results = results })
end

function OPS.reset()
    refReset()
    reply({ op = "reset", ok = true })
end

--- Sent by the bridge when a newer execution takes over. Stand down for good
--- rather than reconnecting — otherwise this client and its replacement evict
--- each other on the retry interval, forever.
function OPS.replaced()
    closed = true
    refReset()
end

--- Run a Lua snippet from the browser console.
---
--- NOTE ON SCOPE: this is the one place rex stops being read-only. The
--- explorer itself still never writes, hooks, or fires anything — but whatever
--- is pasted here runs with full executor privileges. Everything we avoid
--- elsewhere (remotes, hooks, property writes) is reachable from this box.
---
--- print/warn inside the chunk are captured into a buffer and returned rather
--- than reaching the Roblox log, which keeps console output away from
--- LogService.MessageOut — readable by any game LocalScript.
function OPS.exec(msg)
    local code = tostring(msg.code or "")
    if code:match("^%s*$") then return end

    local chunk, compileErr = loadstring(code, "=rex")
    if not chunk then
        return reply({ op = "exec", ok = false,
                       err = scrub(tostring(compileErr)) })
    end

    local out = {}
    local function capture(...)
        local parts = {}
        for i = 1, select("#", ...) do
            parts[i] = scrub(tostring((select(i, ...))))
        end
        out[#out + 1] = table.concat(parts, "\t")
    end

    -- Sandbox only THIS chunk. Reads fall through to the real environment;
    -- writes to undeclared globals land in the proxy table and are discarded
    -- when it goes out of scope, so a snippet cannot leave residue in the
    -- shared environment even by accident.
    pcall(function()
        if setfenv and getfenv then
            setfenv(chunk, setmetatable(
                { print = capture, warn = capture },
                { __index = getfenv(0) }))
        end
    end)

    task.spawn(function()
        local ok, res = pcall(chunk)
        reply({
            op     = "exec",
            ok     = ok,
            out    = out,
            result = (ok and res ~= nil) and scrub(tostring(res)) or nil,
            err    = (not ok) and scrub(tostring(res)) or nil,
        })
    end)
end

--- Shut down cleanly on request from the browser.
function OPS.kill()
    reply({ op = "killed" })
    -- Let the reply flush before the socket closes under it.
    task.delay(0.15, function()
        if teardown then teardown() end
    end)
end

--==========================================================================
-- 8. Connection
--==========================================================================

local function capabilities()
    return {
        reflect   = _getprops ~= nil,
        hidden    = _gethidden ~= nil,
        callbacks = _getcallback ~= nil,
        decompile = _decompile ~= nil,
        bytecode  = _getbytecode ~= nil,
        instances = _getinstances ~= nil,
        clonerefs = _cloneref ~= nil,
        lists     = {
            ["nil"] = _getnil ~= nil,   scripts = _getscripts ~= nil,
            running = _getrunning ~= nil, modules = _getmodules ~= nil,
        },
    }
end

local function handle(raw)
    local Http = Services.HttpService
    if not Http then return end
    local ok, msg = pcall(Http.JSONDecode, Http, raw)
    if not ok or type(msg) ~= "table" then return end

    local op = OPS[msg.op]
    if op then pcall(op, msg) end
end

--- OnMessage/OnClose may be signals or assignable fields depending on the
--- executor; the docs do not say. Handle both rather than assume.
local function attach(sig, fn)
    if typeof(sig) == "RBXScriptSignal"
       or (type(sig) == "table" and type(sig.Connect) == "function") then
        return sig:Connect(fn)
    end
    return nil
end

local connect
local attempts = 0

connect = function()
    if closed then return end

    local ok, ws = pcall(_WebSocket.connect, URL)
    if not ok or not ws then
        attempts = attempts + 1
        if attempts >= RETRY_LIMIT then return end
        task.delay(RETRY_DELAY, connect)
        return
    end

    attempts = 0
    socket = ws

    if not attach(ws.OnMessage, handle) then ws.OnMessage = handle end
    if not attach(ws.OnClose, function()
        socket = nil
        refReset()
        if not closed then task.delay(RETRY_DELAY, connect) end
    end) then
        ws.OnClose = function()
            socket = nil
            refReset()
            if not closed then task.delay(RETRY_DELAY, connect) end
        end
    end

    local exec = "unknown"
    if _identify then
        local okId, name, ver = pcall(_identify)
        if okId and type(name) == "string" then
            exec = name .. (type(ver) == "string" and (" " .. ver) or "")
        end
    end

    reply({ op = "hello", role = "roblox" })
    reply({ op = "ready", executor = scrub(exec), caps = capabilities() })
end

--==========================================================================
-- 9. Teardown
--    Assigned to the forward-declared local from §7 so OPS.kill can reach it,
--    and returned so the caller can trigger it too. A value, not a global.
--
--    Assigned BEFORE connect() so a kill arriving on the first message can
--    never find it nil.
--==========================================================================

teardown = function()
    closed = true
    if socket then pcall(socket.Close, socket) end
    socket = nil
    refReset()
    pcall(refFolder.Destroy, refFolder)
end

connect()

return teardown
