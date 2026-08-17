--[[==========================================================================
    REX — Dex-style explorer, stealth build (v2)
    ------------------------------------------------------------------------
    Invariants:
      * No strong service cache. Services resolve fresh per access through a
        metatable that never rawsets. (§2)
      * No writes to _G / getgenv() / shared. Every name here is a local.
      * No game-instance mutation. Property access is read-only, pcall'd.
      * cloneref() applied to every service and instance before use/storage.
      * NO Lua table anywhere holds a game-instance reference. Identity is
        held by ObjectValue objects that we own, inside gethui(). (§3)
      * UI is parented to gethui(). One file, no HTTP, no module loading.

    -- Why ObjectValues instead of a weak table --------------------------
    v1 kept instances in a weak-valued table. That does not work: cloneref()
    returns a *fresh userdata*, and the DataModel holds no reference to that
    clone. A weak table is therefore the clone's only referent, so the GC
    reclaims it on the next cycle and rows blank out at random.

    The fix keeps the guarantee stronger than the original rule asked for:
    identity lives in pooled ObjectValue instances under our own UI folder.
    No Lua table holds an instance, so there is nothing for the rule to
    constrain. Lifetime is bound to the UI row — collapse a node, run a new
    search, or unload, and the refs are dropped in the same frame. Reads go
    through cloneref(ov.Value), so what leaves the pool is always a clone.

    Deliberately omitted (each would break an invariant):
      property editing, instance serialization, connection listing/firing,
      .Changed watchers for live tree updates (hence the explicit refresh).
==========================================================================]]

--==========================================================================
-- 1. Environment probe — read-only; we define nothing in the global env
--==========================================================================

local _cloneref   = cloneref or clonereference
local _gethui     = gethui
local _decompile  = decompile
local _getnil     = getnilinstances
local _setclip    = setclipboard or toclipboard

-- Optional UNC reflection/inspection. Every one of these is read-only, and
-- every use below is guarded — the explorer degrades to its fallbacks on an
-- executor that lacks them rather than erroring.
local _getprops      = getproperties
local _gethidden     = gethiddenproperties
local _getcallback   = getcallbackvalue or getcallbackmember
local _getinstances  = getinstances
local _getbytecode   = getscriptbytecode or dumpbytecode
local _getscripthash = getscripthash
local _getscripts    = getscripts
local _getrunning    = getrunningscripts
local _getmodules    = getloadedmodules
local _identify      = identifyexecutor

-- Deliberately NOT used, though this environment provides them. Each one
-- breaks an invariant, and the honeypot lesson applies directly:
--   setscriptable / sethiddenproperty / cache.*   -> instance mutation
--   firesignal / replicatesignal / fireclickdetector /
--   fireproximityprompt / firetouchinterest       -> server-visible, and the
--                                                    exact thing bait catches
--   hookfunction / hookmetamethod / oth.* / raknet.* -> detectable hooking
--   saveinstance                                  -> file I/O + strong refs

local cloneref = _cloneref or function(o) return o end

-- Abort SILENTLY if there is no protected UI container. There is deliberately
-- no CoreGui/PlayerGui fallback: PlayerGui is enumerable by the game, and a
-- ChildAdded watcher on it is the single most common way an explorer gets
-- caught on execute.
--
-- The abort emits nothing, and neither does anything else in this file. A
-- LocalScript can connect to LogService.MessageOut and read every warn/print
-- on the client, so any diagnostic string here would be a free signature for
-- a detector to match. Silence costs us a startup message and removes the
-- whole vector.
--
-- If you run this and nothing happens, your executor has no gethui(). Check
-- with:  print(gethui)  -- in a throwaway script, not this one.
if not _gethui then return end

-- Missing cloneref is survivable — the explorer still works, it just no
-- longer masks reference identity. Degrade quietly rather than announce it.
local REF_MASKED = _cloneref ~= nil

local Game = cloneref(game)

--==========================================================================
-- 2. Services — resolved fresh every access, never cached
--==========================================================================

local Services = setmetatable({}, {
    __mode = "v",
    __newindex = function() end,                   -- swallow writes
    __index = function(_, name)
        local ok, svc = pcall(Game.GetService, Game, name)
        if not ok or not svc then return nil end
        return cloneref(svc)
    end,
})

--==========================================================================
-- 5-pre. UI root + palette (needed before the ref pool, which lives in it)
--==========================================================================

local UI_ROOT = _gethui()

-- Re-injection guard with no globals: find and remove a previous instance
-- of ourselves by sentinel name.
local GUI_TAG = "\0rex\0"
for _, child in ipairs(UI_ROOT:GetChildren()) do
    if child.Name == GUI_TAG then pcall(child.Destroy, child) end
end

local COL = {
    bg     = Color3.fromRGB(18, 18, 22),
    panel  = Color3.fromRGB(26, 26, 32),
    bar    = Color3.fromRGB(32, 32, 40),
    row    = Color3.fromRGB(40, 40, 50),
    sel    = Color3.fromRGB(52, 84, 140),
    hover  = Color3.fromRGB(48, 48, 60),
    text   = Color3.fromRGB(228, 228, 236),
    dim    = Color3.fromRGB(140, 140, 154),
    key    = Color3.fromRGB(126, 174, 245),
    good   = Color3.fromRGB(130, 200, 140),
    hidden = Color3.fromRGB(214, 166, 110),   -- non-scriptable properties
    cback  = Color3.fromRGB(198, 148, 226),   -- callback members
}

local FONT   = Enum.Font.Code
local ROW_H  = 17
local CHAR_W = 7            -- approx advance of Code @ TextSize 12

local function new(class, props, parent)
    local o = Instance.new(class)
    for k, v in pairs(props) do o[k] = v end
    o.Parent = parent
    return o
end

local screen = new("ScreenGui", {
    Name = GUI_TAG,
    ResetOnSpawn = false,
    IgnoreGuiInset = true,
    ZIndexBehavior = Enum.ZIndexBehavior.Sibling,
    DisplayOrder = 999999,
}, UI_ROOT)

--==========================================================================
-- 3. Reference pool — ObjectValues, not tables
--    Each live row owns an ObjectValue holding the instance. Reading goes
--    through cloneref(). refReset() drops every ref in one pass.
--==========================================================================

local refFolder = new("Folder", { Name = "r" }, screen)
local ovPool, ovUsed = {}, 0

--- Take a pooled ObjectValue holding `inst`. Returns the ObjectValue.
local function refNew(inst)
    ovUsed = ovUsed + 1
    local ov = ovPool[ovUsed]
    if not ov then
        ov = new("ObjectValue", {}, refFolder)
        ovPool[ovUsed] = ov
    end
    ov.Value = inst
    return ov
end

--- Release every pooled reference. Called before each tree rebuild.
local function refReset()
    for i = 1, ovUsed do ovPool[i].Value = nil end
    ovUsed = 0
end

--- Resolve an ObjectValue back to a cloneref'd instance, or nil if gone.
local function refGet(ov)
    local v = ov and ov.Value
    if not v then return nil end
    return cloneref(v)
end

-- Selection is a single dedicated ObjectValue, outside the row pool so it
-- survives tree rebuilds.
local selRef = new("ObjectValue", { Name = "s" }, refFolder)
local function getSelected() return refGet(selRef) end

--==========================================================================
-- 4. Property inspection
--    Luau has no reflection API and a real dump would need HTTP, so we
--    probe a static candidate list with pcall'd reads. A read that errors
--    just means "not on this class". Reads are invisible to game Lua.
--==========================================================================

-- Always shown first, in this order.
local PINNED = { "Name", "ClassName", "Parent" }

-- Probed alphabetically after the pinned three. `Source` is deliberately
-- absent — it belongs in the source viewer, not as a one-line row.
local PROP_CANDIDATES = {
    "Anchored", "AccountAge", "Active", "Adornee", "Ambient", "AnchorPoint",
    "Angle", "Archivable", "AssemblyAngularVelocity", "AssemblyLinearVelocity",
    "AssemblyMass", "Attachment0", "Attachment1", "AutoRotate", "Axis",
    "BackgroundColor3", "BackgroundTransparency", "BorderSizePixel", "BrickColor",
    "Brightness", "C0", "C1", "CFrame", "CameraMaxZoomDistance", "CameraSubject",
    "CameraType", "CanBeDropped", "CanCollide", "CanQuery", "CanTouch", "Capacity",
    "CastShadow", "CharacterAppearanceId", "ClipsDescendants", "ClockTime",
    "CollisionGroup", "Color", "Disabled", "DisplayName", "DoubleSided", "Duration",
    "Enabled", "Face", "FallenPartsDestroyHeight", "FieldOfView", "FogColor",
    "FogEnd", "FogStart", "Font", "GlobalShadows", "Gravity", "Grip", "Health",
    "HealthDisplayType", "HipHeight", "Image", "ImageColor3", "ImageTransparency",
    "JumpHeight", "JumpPower", "KeyCode", "LevelOfDetail", "Lifetime",
    "LightEmission", "LinkedSource", "Locked", "Looped", "Massless", "Material",
    "MaxActivationDistance", "MaxHealth", "MeshId", "MeshType",
    "ModelStreamingMode", "MoveDirection", "Neutral", "Offset", "Orientation",
    "Part0", "Part1", "PlaceholderText", "PlatformStand", "PlaybackSpeed",
    "Playing", "Position", "PrimaryPart", "Range", "Rate", "Reflectance",
    "RequiresHandle", "RequiresNeck", "ResetOnSpawn", "RigType",
    "RollOffMaxDistance", "RollOffMinDistance", "RootPriority", "Rotation",
    "RunContext", "ScaleType", "Scale", "Selectable", "Shadows", "Shape", "Size",
    "Sit", "SoundId", "Speed", "SpreadAngle", "StreamingEnabled", "Team",
    "TeamColor", "Text", "TextColor3", "TextScaled", "TextSize",
    "TextTransparency", "Texture", "TextureId", "TextureID", "TimeLength",
    "TimeOfDay", "TimePosition", "ToolTip", "Transparency", "UseJumpPower",
    "UserId", "Value", "VertexColor", "Visible", "Volume", "WalkSpeed",
    "Width0", "Width1", "WorldCFrame", "WorldPivot", "WorldPosition", "ZIndex",
}

-- Hoisted so we allocate one closure total, not one per property per click.
local function rawIndex(o, k) return o[k] end

local function fmt(v)
    local t = typeof(v)
    if t == "Instance" then
        return v.Name .. "  <" .. v.ClassName .. ">"
    elseif t == "string" then
        if #v > 120 then v = v:sub(1, 120) .. "…" end
        return '"' .. v:gsub("[\r\n\t]", " ") .. '"'
    elseif t == "Color3" then
        return ("Color3(%d, %d, %d)"):format(
            math.floor(v.R * 255 + 0.5),
            math.floor(v.G * 255 + 0.5),
            math.floor(v.B * 255 + 0.5))
    elseif t == "Vector3" then
        return ("%.2f, %.2f, %.2f"):format(v.X, v.Y, v.Z)
    elseif t == "Vector2" then
        return ("%.2f, %.2f"):format(v.X, v.Y)
    elseif t == "CFrame" then
        local p = v.Position
        return ("%.2f, %.2f, %.2f"):format(p.X, p.Y, p.Z)
    elseif t == "UDim2" then
        return ("{%g, %d}, {%g, %d}"):format(v.X.Scale, v.X.Offset, v.Y.Scale, v.Y.Offset)
    elseif t == "UDim" then
        return ("{%g, %d}"):format(v.Scale, v.Offset)
    elseif t == "NumberRange" then
        return ("%g .. %g"):format(v.Min, v.Max)
    elseif t == "BrickColor" or t == "EnumItem" then
        return tostring(v)
    elseif t == "number" then
        return (v % 1 == 0) and tostring(v) or ("%.3f"):format(v)
    elseif t == "table" then
        return "table (" .. #v .. ")"
    elseif t == "function" then
        -- Never print the address; it varies per run and reads as noise.
        return "function"
    end
    return tostring(v)
end

-- Declared here because both the property reader and the source viewer use it.
local SCRIPT_CLASSES = {
    LocalScript = true, ModuleScript = true, Script = true,
}

-- Callback members cannot be read by normal indexing — the engine errors on
-- access. getcallbackvalue() reads them without invoking anything.
local CALLBACK_PROPS = { "OnClientInvoke", "OnServerInvoke", "OnInvoke" }

-- Source is real but belongs in the viewer, not squashed into a 17px row.
local SKIP_PROPS = { Source = true }

-- Row tags drive colour: 0 pinned, 1 normal, 2 hidden/non-scriptable, 3 callback.
local TAG_PINNED, TAG_NORMAL, TAG_HIDDEN, TAG_CALLBACK = 0, 1, 2, 3

--- Returns an array of {name, formattedValue, tag}. Holds no instance refs.
---
--- Prefers real reflection (getproperties/gethiddenproperties) and falls back
--- to the static candidate list only when the executor has neither. The
--- fallback is a guess and *will* miss properties on classes it doesn't know;
--- reflection is complete.
local function readProperties(inst)
    local out, rest, seen = {}, {}, {}

    local function collect(dest, name, value, tag)
        if seen[name] or SKIP_PROPS[name] then return end
        seen[name] = true
        dest[#dest + 1] = { name, fmt(value), tag }
    end

    for i = 1, #PINNED do
        local ok, val = pcall(rawIndex, inst, PINNED[i])
        if ok and val ~= nil then collect(out, PINNED[i], val, TAG_PINNED) end
    end

    -- Scriptable properties.
    local reflected = false
    if _getprops then
        local ok, props = pcall(_getprops, inst)
        if ok and type(props) == "table" then
            reflected = true
            for name, value in pairs(props) do
                collect(rest, name, value, TAG_NORMAL)
            end
        end
    end
    if not reflected then
        for i = 1, #PROP_CANDIDATES do
            local key = PROP_CANDIDATES[i]
            local ok, val = pcall(rawIndex, inst, key)
            if ok and val ~= nil then collect(rest, key, val, TAG_NORMAL) end
        end
    end

    -- Non-scriptable properties. Read only — we never call setscriptable(),
    -- which would flip a flag on the class and be observable.
    if _gethidden then
        local ok, hidden = pcall(_gethidden, inst)
        if ok and type(hidden) == "table" then
            for name, value in pairs(hidden) do
                collect(rest, name, value, TAG_HIDDEN)
            end
        end
    end

    -- Callbacks. Reading one does NOT invoke it.
    if _getcallback then
        for i = 1, #CALLBACK_PROPS do
            local ok, fn = pcall(_getcallback, inst, CALLBACK_PROPS[i])
            if ok and fn then collect(rest, CALLBACK_PROPS[i], fn, TAG_CALLBACK) end
        end
    end

    -- Script identity, useful for spotting the same script reused everywhere.
    if _getscripthash and SCRIPT_CLASSES[inst.ClassName] then
        local ok, hash = pcall(_getscripthash, inst)
        if ok and type(hash) == "string" then
            collect(rest, "<scripthash>", hash, TAG_HIDDEN)
        end
    end

    table.sort(rest, function(a, b) return a[1] < b[1] end)
    table.move(rest, 1, #rest, #out + 1, out)
    return out
end

--==========================================================================
-- 5. Window chrome
--==========================================================================

local W0, H0 = 740, 480

local window = new("Frame", {
    Size = UDim2.fromOffset(W0, H0),
    Position = UDim2.new(0.5, -W0 / 2, 0.5, -H0 / 2),
    BackgroundColor3 = COL.bg,
    BorderSizePixel = 0,
    Active = true,
}, screen)
new("UICorner", { CornerRadius = UDim.new(0, 6) }, window)
new("UIStroke", { Color = COL.bar, Thickness = 1 }, window)

local titleBar = new("Frame", {
    Size = UDim2.new(1, 0, 0, 26),
    BackgroundColor3 = COL.bar,
    BorderSizePixel = 0,
}, window)
new("UICorner", { CornerRadius = UDim.new(0, 6) }, titleBar)
-- Square off the bottom two corners of the rounded title bar.
new("Frame", {
    Size = UDim2.new(1, 0, 0, 8),
    Position = UDim2.new(0, 0, 1, -8),
    BackgroundColor3 = COL.bar,
    BorderSizePixel = 0,
}, titleBar)

local titleLabel = new("TextLabel", {
    Size = UDim2.new(1, -70, 1, 0),
    Position = UDim2.fromOffset(10, 0),
    BackgroundTransparency = 1,
    Text = "rex",
    TextColor3 = COL.text,
    TextXAlignment = Enum.TextXAlignment.Left,
    Font = FONT,
    TextSize = 13,
    ZIndex = 2,
}, titleBar)

local function chromeBtn(offsetX, label, color)
    return new("TextButton", {
        Size = UDim2.fromOffset(26, 26),
        Position = UDim2.new(1, offsetX, 0, 0),
        BackgroundTransparency = 1,
        Text = label,
        TextColor3 = color or COL.dim,
        Font = FONT,
        TextSize = 14,
        ZIndex = 2,
    }, titleBar)
end

local btnHide  = chromeBtn(-52, "–")
local btnClose = chromeBtn(-26, "×")

--==========================================================================
-- 6. Toolbar
--==========================================================================

local TOOL_Y  = 30
local SPLIT   = 0.42        -- tree/property split

local searchBox = new("TextBox", {
    Size = UDim2.new(SPLIT, -8, 0, 22),
    Position = UDim2.fromOffset(4, TOOL_Y),
    BackgroundColor3 = COL.row,
    BorderSizePixel = 0,
    Text = "",
    PlaceholderText = "  search…   class:Part   for classes",
    TextColor3 = COL.text,
    PlaceholderColor3 = COL.dim,
    Font = FONT,
    TextSize = 12,
    ClearTextOnFocus = false,
}, window)
new("UICorner", { CornerRadius = UDim.new(0, 4) }, searchBox)

local toolX = 0
local function toolBtn(w, label)
    local b = new("TextButton", {
        Size = UDim2.fromOffset(w, 22),
        Position = UDim2.new(SPLIT, toolX + 2, 0, TOOL_Y),
        BackgroundColor3 = COL.row,
        BorderSizePixel = 0,
        Text = label,
        TextColor3 = COL.text,
        Font = FONT,
        TextSize = 12,
        AutoButtonColor = true,
    }, window)
    new("UICorner", { CornerRadius = UDim.new(0, 4) }, b)
    toolX = toolX + w + 3
    return b
end

local btnRefresh   = toolBtn(62, "refresh")
local btnSource    = toolBtn(72, "source")
local btnCopyPath  = toolBtn(72, "copy path")
local btnLists     = toolBtn(58, "lists")
local btnUnload    = toolBtn(62, "unload")

--==========================================================================
-- 7. Panes
--==========================================================================

local PANE_Y   = TOOL_Y + 26
local PANE_PAD = 22 + PANE_Y   -- top offset + status bar height

local treePane = new("ScrollingFrame", {
    Size = UDim2.new(SPLIT, -8, 1, -PANE_PAD - 4),
    Position = UDim2.fromOffset(4, PANE_Y),
    BackgroundColor3 = COL.panel,
    BorderSizePixel = 0,
    ScrollBarThickness = 5,
    ScrollBarImageColor3 = COL.row,
    CanvasSize = UDim2.new(),
    ScrollingDirection = Enum.ScrollingDirection.XY,
    ClipsDescendants = true,
}, window)
new("UICorner", { CornerRadius = UDim.new(0, 4) }, treePane)

local propPane = new("ScrollingFrame", {
    Size = UDim2.new(1 - SPLIT, -8, 1, -PANE_PAD - 4),
    Position = UDim2.new(SPLIT, 0, 0, PANE_Y),
    BackgroundColor3 = COL.panel,
    BorderSizePixel = 0,
    ScrollBarThickness = 5,
    ScrollBarImageColor3 = COL.row,
    CanvasSize = UDim2.new(),
    ScrollingDirection = Enum.ScrollingDirection.XY,
    ClipsDescendants = true,
}, window)
new("UICorner", { CornerRadius = UDim.new(0, 4) }, propPane)

local statusBar = new("TextLabel", {
    Size = UDim2.new(1, -8, 0, 18),
    Position = UDim2.new(0, 6, 1, -20),
    BackgroundTransparency = 1,
    Text = "ready",
    TextColor3 = COL.dim,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextTruncate = Enum.TextTruncate.AtEnd,
    Font = FONT,
    TextSize = 11,
}, window)

local function status(msg, ok)
    statusBar.Text = msg
    statusBar.TextColor3 = ok and COL.good or COL.dim
end

--==========================================================================
-- 8. Source viewer overlay
--    Roblox stops rendering a TextLabel somewhere around 16k characters, so
--    v1's single 40k-char label showed nothing. Source is chunked across
--    several labels with a line-number gutter baked in.
--==========================================================================

local SRC_CHUNK  = 120       -- lines per label
local SRC_MAXLIN = 6000      -- hard cap on rendered lines

local overlay = new("Frame", {
    Size = UDim2.new(1, -8, 1, -PANE_Y - 26),
    Position = UDim2.fromOffset(4, PANE_Y),
    BackgroundColor3 = COL.panel,
    BorderSizePixel = 0,
    Visible = false,
    ZIndex = 10,
}, window)
new("UICorner", { CornerRadius = UDim.new(0, 4) }, overlay)

local srcScroll = new("ScrollingFrame", {
    Size = UDim2.new(1, 0, 1, -24),
    BackgroundTransparency = 1,
    BorderSizePixel = 0,
    ScrollBarThickness = 5,
    ScrollBarImageColor3 = COL.row,
    CanvasSize = UDim2.new(),
    ScrollingDirection = Enum.ScrollingDirection.XY,
    ZIndex = 10,
    ClipsDescendants = true,
}, overlay)

local srcClose = new("TextButton", {
    Size = UDim2.new(0.5, -2, 0, 20),
    Position = UDim2.new(0, 0, 1, -20),
    BackgroundColor3 = COL.row,
    BorderSizePixel = 0,
    Text = "close",
    TextColor3 = COL.text,
    Font = FONT, TextSize = 12, ZIndex = 11,
}, overlay)

local srcCopy = new("TextButton", {
    Size = UDim2.new(0.5, -2, 0, 20),
    Position = UDim2.new(0.5, 2, 1, -20),
    BackgroundColor3 = COL.row,
    BorderSizePixel = 0,
    Text = "copy source",
    TextColor3 = COL.text,
    Font = FONT, TextSize = 12, ZIndex = 11,
}, overlay)

local srcChunks = {}         -- pooled TextLabels
local srcBuffer               -- last decompiled string, for the copy button

local function clearSource()
    for i = 1, #srcChunks do srcChunks[i].Visible = false end
    srcScroll.CanvasSize = UDim2.new()
    srcBuffer = nil
end

--- Render `text` into the overlay, chunked and line-numbered.
local function renderSource(text)
    for i = 1, #srcChunks do srcChunks[i].Visible = false end
    srcBuffer = text

    -- Split into lines (bounded), then group into chunks.
    local lines, n = {}, 0
    for line in (text .. "\n"):gmatch("([^\n]*)\n") do
        n = n + 1
        lines[n] = line
        if n >= SRC_MAXLIN then break end
    end

    -- Measure first: chunk labels need a final width, and a label narrower
    -- than the canvas clips its own text instead of scrolling.
    local widest = 0
    for i = 1, n do
        local len = #lines[i] + 7          -- + gutter
        if len > widest then widest = len end
    end
    local labelW = math.max(600, widest * CHAR_W + 24)

    local chunkIdx, y = 0, 0
    for start = 1, n, SRC_CHUNK do
        local stop = math.min(start + SRC_CHUNK - 1, n)
        local buf = table.create(stop - start + 1)
        for i = start, stop do
            buf[#buf + 1] = ("%5d  %s"):format(i, lines[i])
        end

        chunkIdx = chunkIdx + 1
        local lbl = srcChunks[chunkIdx]
        if not lbl then
            lbl = new("TextLabel", {
                BackgroundTransparency = 1,
                TextColor3 = COL.text,
                TextXAlignment = Enum.TextXAlignment.Left,
                TextYAlignment = Enum.TextYAlignment.Top,
                Font = FONT,
                TextSize = 12,
                ZIndex = 10,
                RichText = false,
            }, srcScroll)
            srcChunks[chunkIdx] = lbl
        end
        local h = (stop - start + 1) * 14
        lbl.Text = table.concat(buf, "\n")
        lbl.Position = UDim2.fromOffset(6, y)
        lbl.Size = UDim2.fromOffset(labelW, h)
        lbl.Visible = true
        y = y + h
        buf = nil
    end

    lines = nil
    srcScroll.CanvasSize = UDim2.fromOffset(labelW + 12, y + 8)
    srcScroll.CanvasPosition = Vector2.zero
    overlay.Visible = true
    status(("source: %d lines%s"):format(n, n >= SRC_MAXLIN and " (truncated)" or ""), true)
end

local function showMessage(msg)
    renderSource(msg)
end

--==========================================================================
-- 9. Tree state
--    `flat` holds ObjectValues (our own instances) — never game instances.
--    Expansion is keyed by path string so it survives a rebuild, which is
--    what makes `refresh` keep your place instead of collapsing everything.
--==========================================================================

local flat      = {}     -- { {ref=ObjectValue, depth=n, kids=n, key=string} }
local expanded  = {}     -- [pathKey] = true
local selectedKey
local rowPool   = {}     -- { {arrow=TextButton, main=TextButton} }
local searchMode = false

local render, rebuild

--- Cheap stable-ish key. Full path via names; collisions between same-named
--- siblings just share expansion state, which is harmless.
local function pathKey(parentKey, inst)
    return parentKey .. "\1" .. inst.Name .. "\2" .. inst.ClassName
end

--- Walk the expanded tree into `flat`, taking a fresh ObjectValue per row.
local function flatten()
    table.clear(flat)
    refReset()

    local function walk(children, depth, parentKey)
        for i = 1, #children do
            local inst = children[i]
            local ok, kids = pcall(inst.GetChildren, inst)
            if ok then
                local key = pathKey(parentKey, inst)
                flat[#flat + 1] = {
                    ref   = refNew(cloneref(inst)),
                    depth = depth,
                    kids  = #kids,
                    key   = key,
                }
                if expanded[key] and #kids > 0 then
                    walk(kids, depth + 1, key)
                end
                kids = nil
            end
        end
    end

    local top = Game:GetChildren()
    walk(top, 0, "")
    top = nil
end

rebuild = function()
    searchMode = false
    flatten()
    render()
end

--==========================================================================
-- 10. Property panel
--==========================================================================

local propRows = {}

local function showProperties(inst)
    for i = 1, #propRows do propRows[i].Visible = false end
    if not inst then
        propPane.CanvasSize = UDim2.new()
        return
    end

    local props = readProperties(inst)
    local widest = 0

    for i = 1, #props do
        local row = propRows[i]
        if not row then
            row = new("TextLabel", {
                BackgroundTransparency = 1,
                TextXAlignment = Enum.TextXAlignment.Left,
                Font = FONT,
                TextSize = 12,
            }, propPane)
            propRows[i] = row
        end
        local name, value, tag = props[i][1], props[i][2], props[i][3]
        -- Mark hidden properties so a non-scriptable value is never mistaken
        -- for one the game itself can read.
        local prefix = (tag == TAG_HIDDEN) and "· " or ""
        local text = prefix .. name .. "  =  " .. value
        if #text > widest then widest = #text end
        row.Text = text
        row.TextColor3 = (tag == TAG_PINNED and COL.key)
            or (tag == TAG_HIDDEN and COL.hidden)
            or (tag == TAG_CALLBACK and COL.cback)
            or COL.text
        row.Position = UDim2.fromOffset(6, (i - 1) * ROW_H)
        row.Size = UDim2.fromOffset(#text * CHAR_W + 20, ROW_H)
        row.Visible = true
    end

    propPane.CanvasSize = UDim2.fromOffset(widest * CHAR_W + 26, #props * ROW_H + 4)
    props = nil
end

local function selectRow(node)
    local inst = refGet(node.ref)
    if not inst then return end
    selectedKey = node.key
    selRef.Value = inst
    showProperties(inst)

    local ok, full = pcall(inst.GetFullName, inst)
    status(ok and full or inst.Name)
    render()
end

--==========================================================================
-- 11. Tree rendering
--==========================================================================

local INDENT = 12

function render()
    for i = 1, #rowPool do
        rowPool[i].arrow.Visible = false
        rowPool[i].main.Visible = false
    end

    local widest = 0
    local shown = 0

    for i = 1, #flat do
        local node = flat[i]
        local inst = refGet(node.ref)
        if inst then
            shown = shown + 1
            local row = rowPool[i]
            if not row then
                local arrow = new("TextButton", {
                    Size = UDim2.fromOffset(14, ROW_H),
                    BackgroundTransparency = 1,
                    Text = "",
                    TextColor3 = COL.dim,
                    Font = FONT,
                    TextSize = 11,
                    AutoButtonColor = false,
                }, treePane)
                local main = new("TextButton", {
                    BackgroundColor3 = COL.sel,
                    BackgroundTransparency = 1,
                    BorderSizePixel = 0,
                    Text = "",
                    TextColor3 = COL.text,
                    TextXAlignment = Enum.TextXAlignment.Left,
                    Font = FONT,
                    TextSize = 12,
                    AutoButtonColor = false,
                }, treePane)
                row = { arrow = arrow, main = main, idx = i }
                rowPool[i] = row

                -- Handlers bound once; they read the row's current node
                -- through the pool index, which render() keeps in sync.
                arrow.MouseButton1Click:Connect(function()
                    local n = flat[row.idx]
                    if not n or n.kids == 0 or searchMode then return end
                    expanded[n.key] = (not expanded[n.key]) or nil
                    flatten()
                    render()
                end)
                main.MouseButton1Click:Connect(function()
                    local n = flat[row.idx]
                    if not n then return end
                    -- Clicking an already-selected expandable row toggles it,
                    -- so you can drill in without hitting the small arrow.
                    if n.key == selectedKey and n.kids > 0 and not searchMode then
                        expanded[n.key] = (not expanded[n.key]) or nil
                        flatten()
                        render()
                        return
                    end
                    selectRow(n)
                end)
                main.MouseEnter:Connect(function()
                    local n = flat[row.idx]
                    if n and n.key ~= selectedKey then
                        main.BackgroundColor3 = COL.hover
                        main.BackgroundTransparency = 0
                    end
                end)
                main.MouseLeave:Connect(function()
                    local n = flat[row.idx]
                    if n and n.key ~= selectedKey then
                        main.BackgroundTransparency = 1
                    end
                end)
            end

            row.idx = i
            local y = (i - 1) * ROW_H
            local x = 4 + node.depth * INDENT

            -- Search results are a flat list: show the full path instead of
            -- a bare name, otherwise every hit looks identical.
            local label
            if searchMode then
                local ok, full = pcall(inst.GetFullName, inst)
                label = (ok and full or inst.Name) .. "  ·  " .. inst.ClassName
            else
                label = inst.Name .. "  ·  " .. inst.ClassName
            end

            row.arrow.Position = UDim2.fromOffset(x, y)
            row.arrow.Text = (node.kids > 0 and not searchMode)
                and (expanded[node.key] and "▼" or "▶") or ""
            row.arrow.Visible = true

            local w = #label * CHAR_W + 16
            row.main.Position = UDim2.fromOffset(x + 16, y)
            row.main.Size = UDim2.fromOffset(math.max(w, 240), ROW_H)
            row.main.Text = label
            row.main.TextColor3 = (node.kids > 0) and COL.text or COL.dim

            local isSel = node.key == selectedKey
            row.main.BackgroundColor3 = isSel and COL.sel or COL.hover
            row.main.BackgroundTransparency = isSel and 0 or 1
            row.main.Visible = true

            local total = x + 16 + w
            if total > widest then widest = total end
        end
    end

    -- Only advertise horizontal canvas when content actually overflows,
    -- otherwise you get a permanent phantom scrollbar.
    local viewW = treePane.AbsoluteSize.X
    treePane.CanvasSize = UDim2.fromOffset(
        widest > viewW and widest + 8 or 0,
        #flat * ROW_H + 4
    )
    return shown
end

--==========================================================================
-- 12. Search
--==========================================================================

local SEARCH_CAP = 300

local searchToken = 0        -- cancels an in-flight search on a new query

local function runSearch(query)
    query = (query or ""):match("^%s*(.-)%s*$")
    if query == "" then
        rebuild()
        status("ready")
        return
    end

    searchToken = searchToken + 1
    local myToken = searchToken

    local byClass = false
    local cls = query:match("^class:%s*(.+)$")
    if cls then byClass, query = true, cls end
    local needle = query:lower()

    searchMode = true
    selectedKey = nil
    table.clear(flat)
    refReset()
    status("searching…")

    task.spawn(function()
        -- One temporary strong array, scoped to this function and dropped
        -- before we hand control back. Nothing long-lived is created.
        --
        -- getinstances() beats GetDescendants(): it includes nil-parented
        -- objects, which is where anything interesting tends to hide. It also
        -- returns OUR OWN UI, so self-filter below is not optional.
        local ok, all
        if _getinstances then
            ok, all = pcall(_getinstances)
        end
        if not ok or type(all) ~= "table" then
            ok, all = pcall(Game.GetDescendants, Game)
        end
        if not ok then status("search failed: " .. tostring(all)); return end

        local hits, scanned = 0, 0
        for i = 1, #all do
            if searchToken ~= myToken then all = nil; return end

            local inst = all[i]
            -- Never surface our own UI in results.
            local okDesc, isDesc = pcall(inst.IsDescendantOf, inst, screen)
            local isOurs = (inst == screen) or (okDesc and isDesc)

            local gotField, field = pcall(rawIndex, inst, byClass and "ClassName" or "Name")
            if not isOurs and gotField and type(field) == "string"
               and field:lower():find(needle, 1, true) then
                hits = hits + 1
                flat[hits] = {
                    ref   = refNew(cloneref(inst)),
                    depth = 0,
                    kids  = 0,
                    key   = "\3search\3" .. hits,
                }
                if hits >= SEARCH_CAP then break end
            end

            scanned = scanned + 1
            if scanned % 3000 == 0 then task.wait() end
        end
        all = nil

        if searchToken ~= myToken then return end
        render()
        status(("%d match%s%s of %d scanned")
            :format(hits, hits == 1 and "" or "es",
                    hits >= SEARCH_CAP and " (capped)" or "", scanned), hits > 0)
    end)
end

--==========================================================================
-- 13. Source / decompilation
--==========================================================================

--- Render a byte string as an offset/hex/ASCII dump. Used when a script will
--- not decompile — mangled bytecode still tells you strings and structure.
local function hexDump(bytes, maxBytes)
    local n = math.min(#bytes, maxBytes)
    local lines = table.create(math.ceil(n / 16) + 2)
    for i = 1, n, 16 do
        local chunk = bytes:sub(i, math.min(i + 15, n))
        local hex = chunk:gsub(".", function(c) return ("%02x "):format(c:byte()) end)
        local ascii = chunk:gsub("[^\32-\126]", ".")
        lines[#lines + 1] = ("%08x  %-48s |%s|"):format(i - 1, hex, ascii)
    end
    if #bytes > n then
        lines[#lines + 1] = ("-- truncated, %d of %d bytes shown --"):format(n, #bytes)
    end
    return table.concat(lines, "\n")
end

local function showSource()
    local inst = getSelected()
    if not inst then
        showMessage("nothing selected.")
        return
    end
    if not SCRIPT_CLASSES[inst.ClassName] then
        showMessage(inst.ClassName .. " is not a script container.")
        return
    end

    renderSource("decompiling " .. inst.Name .. " …")

    task.spawn(function()
        local src

        -- 1. Literal source, if the executor exposes it.
        local ok, res = pcall(rawIndex, inst, "Source")
        if ok and type(res) == "string" and #res > 0 then
            src = res
        end

        -- 2. Decompiler.
        if not src and _decompile then
            local ok2, res2 = pcall(_decompile, inst)
            if ok2 and type(res2) == "string" and #res2 > 0 then
                src = res2
            end
        end

        -- 3. Raw bytecode. A decompiler that chokes on a heavily obfuscated
        --    script still leaves readable string constants in the dump.
        if not src and _getbytecode then
            local ok3, bc = pcall(_getbytecode, inst)
            if ok3 and type(bc) == "string" and #bc > 0 then
                src = "-- decompile failed; raw bytecode follows.\n"
                   .. "-- string constants are usually still legible.\n\n"
                   .. hexDump(bc, 65536)
            end
        end

        if not src then
            src = "could not recover source.\n\n"
                .. "decompile: " .. (_decompile and "available" or "MISSING") .. "\n"
                .. "bytecode:  " .. (_getbytecode and "available" or "MISSING")
        end

        renderSource(src)
        src = nil
    end)
end

--==========================================================================
-- 14. Nil-instance view
--==========================================================================

-- The button cycles through these. Each source is a plain read.
local LIST_VIEWS = {
    { label = "nil",     fn = _getnil,     desc = "nil-parented instances" },
    { label = "scripts", fn = _getscripts, desc = "script instances" },
    { label = "running", fn = _getrunning, desc = "running scripts" },
    { label = "modules", fn = _getmodules, desc = "loaded modules" },
}
local listIndex = 0

local function showList()
    -- Advance to the next view the executor actually supports.
    local tried = 0
    repeat
        listIndex = (listIndex % #LIST_VIEWS) + 1
        tried = tried + 1
    until LIST_VIEWS[listIndex].fn or tried >= #LIST_VIEWS

    local view = LIST_VIEWS[listIndex]
    if not view.fn then
        showMessage("this executor exposes none of: getnilinstances, "
            .. "getscripts, getrunningscripts, getloadedmodules.")
        return
    end

    searchMode = true
    selectedKey = nil
    table.clear(flat)
    refReset()

    local ok, list = pcall(view.fn)
    if not ok or type(list) ~= "table" then
        status(view.label .. " lookup failed")
        render()
        return
    end

    local n = 0
    for i = 1, #list do
        local inst = list[i]
        if typeof(inst) == "Instance" and n < SEARCH_CAP then
            local okDesc, isDesc = pcall(inst.IsDescendantOf, inst, screen)
            if inst ~= screen and not (okDesc and isDesc) then
                n = n + 1
                flat[n] = {
                    ref = refNew(cloneref(inst)),
                    depth = 0, kids = 0,
                    key = "\3list\3" .. n,
                }
            end
        end
    end
    list = nil
    render()
    status(("%d %s%s"):format(n, view.desc,
        n >= SEARCH_CAP and " (capped)" or ""), n > 0)
end

--==========================================================================
-- 15. Input wiring, resize, teardown
--==========================================================================

local conns = {}
local function bind(signal, fn) conns[#conns + 1] = signal:Connect(fn) end

local unload
unload = function()
    for i = 1, #conns do pcall(function() conns[i]:Disconnect() end) end
    table.clear(conns)
    refReset()
    selRef.Value = nil
    pcall(screen.Destroy, screen)
    table.clear(flat); table.clear(expanded)
    table.clear(rowPool); table.clear(propRows); table.clear(srcChunks)
    table.clear(ovPool)
    srcBuffer = nil
end

bind(btnUnload.MouseButton1Click, unload)
bind(btnClose.MouseButton1Click, unload)
bind(btnHide.MouseButton1Click, function() window.Visible = false end)

bind(btnRefresh.MouseButton1Click, function()
    searchBox.Text = ""
    overlay.Visible = false
    clearSource()
    rebuild()
    showProperties(getSelected())
    status("refreshed — " .. #flat .. " rows")
end)

bind(btnSource.MouseButton1Click, showSource)
bind(btnLists.MouseButton1Click, showList)
bind(srcClose.MouseButton1Click, function()
    overlay.Visible = false
    clearSource()
end)

bind(srcCopy.MouseButton1Click, function()
    if not _setclip then return status("setclipboard() unavailable") end
    if not srcBuffer then return end
    pcall(_setclip, srcBuffer)
    status("source copied (" .. #srcBuffer .. " chars)", true)
end)

bind(btnCopyPath.MouseButton1Click, function()
    local inst = getSelected()
    if not inst then return status("nothing selected") end
    local ok, full = pcall(inst.GetFullName, inst)
    if not ok then return status("could not resolve path") end
    if not _setclip then return status(full) end
    pcall(_setclip, full)
    status("copied: " .. full, true)
end)

bind(searchBox.FocusLost, function(enter)
    if enter then runSearch(searchBox.Text) end
end)

-- Keep the tree canvas honest when the pane is resized.
bind(treePane:GetPropertyChangedSignal("AbsoluteSize"), function()
    if #flat > 0 then render() end
end)

-- Drag + resize. Both operate purely on our own frame.
do
    local dragging, resizing, origin, startPos, startSize

    local grip = new("TextButton", {
        Size = UDim2.fromOffset(14, 14),
        Position = UDim2.new(1, -15, 1, -15),
        BackgroundTransparency = 1,
        Text = "◢",
        TextColor3 = COL.dim,
        Font = FONT,
        TextSize = 12,
        ZIndex = 20,
    }, window)

    local function down(input)
        return input.UserInputType == Enum.UserInputType.MouseButton1
            or input.UserInputType == Enum.UserInputType.Touch
    end
    local function move(input)
        return input.UserInputType == Enum.UserInputType.MouseMovement
            or input.UserInputType == Enum.UserInputType.Touch
    end

    bind(titleBar.InputBegan, function(input)
        if down(input) then
            dragging, origin, startPos = true, input.Position, window.Position
        end
    end)
    bind(grip.InputBegan, function(input)
        if down(input) then
            resizing, origin, startSize = true, input.Position, window.AbsoluteSize
        end
    end)

    -- UserInputService is fetched fresh; the local dies with this block.
    -- These two connections are the only game-side signals we touch.
    local UIS = Services.UserInputService
    if UIS then
        bind(UIS.InputChanged, function(input)
            if not move(input) then return end
            local d = input.Position - origin
            if dragging then
                window.Position = UDim2.new(
                    startPos.X.Scale, startPos.X.Offset + d.X,
                    startPos.Y.Scale, startPos.Y.Offset + d.Y)
            elseif resizing then
                -- 660 is the width at which the toolbar row stops overlapping.
                window.Size = UDim2.fromOffset(
                    math.max(660, startSize.X + d.X),
                    math.max(300, startSize.Y + d.Y))
            end
        end)
        bind(UIS.InputEnded, function(input)
            if down(input) then dragging, resizing = false, false end
        end)
        bind(UIS.InputBegan, function(input, gpe)
            if not gpe and input.KeyCode == Enum.KeyCode.RightControl then
                window.Visible = not window.Visible
            end
        end)
    end
end

--==========================================================================
-- 16. Boot
--==========================================================================

-- Open Workspace and Players by default — the two nodes anyone opens first.
for _, name in ipairs({ "Workspace", "Players" }) do
    local svc = Game:FindFirstChild(name)
    if svc then expanded[pathKey("", svc)] = true end
end

rebuild()

-- Startup state goes to the status bar, never to the console. This text
-- lives inside gethui() and is unreadable by the game.
do
    local exec = "unknown executor"
    if _identify then
        local ok, name, ver = pcall(_identify)
        if ok and type(name) == "string" then
            exec = name .. (type(ver) == "string" and (" " .. ver) or "")
        end
    end
    -- Reflection is the difference between a complete property list and a
    -- guess, so say which one you're looking at.
    status(("ready · %d rows · %s · props:%s%s"):format(
        #flat, exec,
        _getprops and "reflect" or "guess",
        REF_MASKED and "" or " · NO CLONEREF"))
end

-- The teardown function is the only handle we expose, and it is a value,
-- not a global. Nothing is written to any shared environment.
return unload
