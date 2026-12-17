import Circuitry.Schematic
import ProofWidgets.Component.InteractiveSvg
import ProofWidgets.Component.HtmlDisplay

/-!
Interactive visualization of `Circuit`/`Block` values in the InfoView,
built on top of `ProofWidgets.Svg.InteractiveSvg`.

* **Visualize concrete circuits** (point 3): `#visualize myCircuit`
  draws the gate-level diagram.
* **Explore hierarchy / click to see definitions** (point 4): clicking a
  named block (drawn as a labeled box) drills into it, showing its
  internal gates/sub-blocks; clicking a breadcrumb above goes back out to
  that level. Clicking a leaf
  gate shows its primitive and wiring in the info panel below the
  diagram.

The whole `Circuit`/`Block` pair travels with the interactive state (it is
small, `ToJson`/`FromJson`-encodable data), so the single RPC method
`updateCircuitSvg` defined here can render *any* circuit built with this
library -- including user-defined gates/blocks (point 4: "define your own
gates ... can also be visualized").
-/

namespace Circuitry
open ProofWidgets Svg Lean Server

/-- The interactive state backing the circuit widget: the circuit and its
block hierarchy (so this is fully self-contained and can be serialized to
the client and back), which block we are currently drilled into (`path`,
relative to the root), and a text description of whatever was last
clicked. -/
structure CircuitVizState where
  title    : String
  circuit  : Circuit
  root     : Block
  path     : List Nat := []
  infoText : String := "Click a block to expand it, or a gate to inspect it."
  deriving ToJson, FromJson, Inhabited

-- InteractiveSvg requires a static coordinate type. All geometry uses `.px`;
-- the actual viewBox is supplied separately for each hierarchy level.
def frame : Svg.Frame := { xmin := 0, ymin := 0, xSize := 1, width := 1, height := 1 }

/-- Encode a drill-down path as a DOM-safe id string, e.g. `[2, 0] ↦
"p-2-0"` (and `[] ↦ "p"`). We read this back out of `action.id` directly
(see `circuitIsvg.update`) rather than via the generic `InteractiveSvg`
`data`/`getData`/`selected` machinery, which is designed for *dragging*
(it only becomes available one action *after* the element was clicked) --
not for "act immediately on click", which is what we need here. -/
def encodePath (p : List Nat) : String := "-".intercalate ("p" :: p.map toString)

def decodePath (s : String) : Option (List Nat) :=
  match s.splitOn "-" with
  | "p" :: rest => rest.mapM (·.toNat?)
  | _ => none

/-- `Float.toInt` isn't exposed by core Lean; this mirrors the private
helper `ProofWidgets.Svg.Float.toInt` used internally by `InteractiveSvg`. -/
def floatToInt (x : Float) : Int :=
  if x ≥ 0 then (x.toUInt64.toNat : Int) else -((-x).toUInt64.toNat : Int)

/-- A text label at `p`. This is *exactly* centered on `p` (via real CSS
`text-anchor`/`dominant-baseline` centering) and uses a theme-aware color
-- but only once rendered through `elementToThemedHtml` below, which
bypasses `Shape.text`'s default (non-centering, fixed-color) `toHtml`
conversion; the `Svg.Element` built here just carries the position and
content (its `.setFill` call is purely an internal marker, overridden by
`elementToThemedHtml`, not a real final color). -/
def centeredText (p : Svg.Point frame) (s : String) (fontSize : Nat) : Svg.Element frame :=
  (Svg.text p s (.px fontSize)).setFill (0.1, 0.1, 0.1)

/-- A text label shifted a few pixels *above* the given point (rather
than centered exactly on it), for annotating a wire (e.g. `in0`, `out0`)
without the label overlapping the wire itself. -/
def labelAbove (p : Svg.Point frame) (s : String) (fontSize : Nat) : Svg.Element frame :=
  let (x, y) := p.toPixels
  centeredText (.px x (y - 10)) s fontSize

/-- A marker fill color we attach to boxes purely to tag *which kind* of
box they are (`isBlock`, the "up" button, a primitive gate, ...);
`elementToThemedHtml` reads it back out to pick an actual (theme
appropriate) fill -- it's never used as a literal final color. -/
def blockMarker : Svg.Color := (0.75, 0.85, 1.0)
def primMarker : Svg.Color := (0.95, 0.9, 0.7)

def diagram (st : CircuitVizState) : Schematic.Drawing :=
  let b := resolveBlock st.root st.path
  Schematic.draw b.inputs b.outputs (blockItems st.circuit b) st.root.wireNames

/-- ANSI-style outlines inside the existing routing envelope. The OR's back is
    a quadratic Bézier with a linear y parameter: x(t) = left + 40*t*(1-t).
    Terminate each input at that curve, not at the box bounding it. -/
def primitiveSymbol (b : Schematic.Box) (id : String) : Option (Array (Svg.Element frame)) := Id.run do
  let p := b.item
  if p.isBlock || !( ["AND", "OR", "NOT"].contains p.name) then return none
  let left := b.x + 8
  let right := b.x + b.symbolWidth - 24
  let cy := b.y + b.height/2
  let top := b.y + 8
  let bot := b.y + b.height - 8
  let mut outline := ""
  match p.name with
  | "AND" =>
    let shoulder := right - 28
    outline := s!"M {left} {top} H {shoulder} A 28 {(bot-top)/2} 0 0 1 {shoulder} {bot} H {left} Z"
  | "OR" =>
    outline := s!"M {left} {top} Q {right-18} {top} {right} {cy} Q {right-18} {bot} {left} {bot} Q {left+20} {cy} {left} {top} Z"
  | _ =>
    -- The two arcs form a hollow inversion bubble tangent to the tip.
    outline := s!"M {left} {top} L {right-10} {cy} L {left} {bot} Z M {right-10} {cy} a 5 5 0 1 0 10 0 a 5 5 0 1 0 -10 0 Z"
  let mut leads := ""
  for i in [:p.inputs.length] do
    let y := b.y + Schematic.inputOffset p.toItem i
    let t := (y-top).toFloat / (bot-top).toFloat
    let x := if p.name == "OR" then left.toFloat + 40*t*(1-t) else left.toFloat
    leads := leads ++ s!"M {b.x} {y} H {x} "
  let oy := if b.centeredOutput then cy else b.y + Schematic.outputOffset p.toItem 0
  leads := leads ++ (if oy == cy then s!"M {right} {cy} H {b.x+b.width}" else
    s!"M {right} {cy} H {right+12} V {oy} H {b.x+b.width}")
  return some #[Svg.path leads, (Svg.path outline).setFill primMarker |>.setId id]

def renderDrawing (st : CircuitVizState) (d : Schematic.Drawing) : Svg frame := Id.run do
  let paths := d.segments.map fun s => #[s.a,s.b]
  let mut elements := (routeAllWires paths).map fun path =>
    (Svg.path path : Svg.Element frame).setStroke (0.2,0.2,0.2) (.px 2)
  for (x,y) in d.dots do
    elements := elements.push <| (Svg.circle (.px x y) (.px 3)).setFill (0.0,0.0,0.0)
  for b in d.boxes do
    let p := b.item
    let id := if p.isBlock then encodePath (st.path ++ [p.childIdx]) else s!"leaf_{p.col}_{p.row}"
    if let some symbol := primitiveSymbol b id then
      elements := elements ++ symbol
      continue
    -- Like `primitiveSymbol`: draw the box at its own natural width (so a
    -- short name like "XOR" doesn't get visibly stretched just because it
    -- shares a column with e.g. a wider "AND"), and bridge any leftover
    -- gap up to the shared column boundary with plain lead-out wires (one
    -- per output pin -- unlike primitives, blocks can have several).
    elements := elements.push <| (Svg.rect (.px b.x b.y) (.px b.symbolWidth) (.px b.height))
      |>.setFill (if p.isBlock then blockMarker else primMarker) |>.setId id
    elements := elements.push <| centeredText (.px (b.x+b.symbolWidth/2) (b.y+b.height/2)) p.name 13
    if b.symbolWidth < b.width then
      let mut leadD := ""
      for i in [:p.outputs.length] do
        let y := b.y + Schematic.outputOffset p.toItem i
        leadD := leadD ++ s!"M {b.x+b.symbolWidth} {y} H {b.x+b.width} "
      unless leadD.isEmpty do elements := elements.push (Svg.path leadD)
  for (name,x,y) in d.labels do
    elements := elements.push <| labelAbove (.px x y) name 12
  return { elements }

def renderLevel (st : CircuitVizState) := renderDrawing st (diagram st)

/-- Describe one item (used for the info panel when a leaf gate is
clicked, or just to show hover info). -/
def describeAt (st : CircuitVizState) (path : List Nat) : String :=
  let b := resolveBlock st.root path
  s!"Block \"{b.name}\": inputs={b.inputs}, outputs={b.outputs}, " ++
    s!"gates [{b.gateLo}, {b.gateHi}), sub-blocks={b.children.size}"

/-- The generic `InteractiveSvg` instance driving the widget: clicking a
block box drills into it (and clicking a breadcrumb pops back out). We act
directly on `action.id` (available immediately on the very click that
produced it), not on the generic `data`/`getData`/`selected` machinery
(which lags by one action, since it's designed for click-and-drag). -/
def circuitIsvg : InteractiveSvg CircuitVizState where
  init := { title := "(empty)", circuit := { numInputs := 0, gates := #[], outputs := #[] },
            root := { name := "(empty)", inputs := [], outputs := [], gateLo := 0, gateHi := 0 } }
  frame := frame
  update _time _Δt action _mouseStart _mouseEnd _selected _getData state :=
    if action.kind == .mousedown then
      match action.id with
      | some id =>
        match decodePath (id.dropPrefix "crumb:").toString with
        | some newPath => { state with path := newPath, infoText := describeAt state newPath }
        | none => state
      | none => state
    else
      state
  render _time _mouseStart _mouseEnd state :=
    renderLevel state

/-- Convert one `Svg.Element` to `Html` ourselves, instead of using the
library's `Element.toHtml` -- which always emits a literal, fixed
`rgb(...)` (or `fill="none"`) -- so that text and wires can instead use
`var(--vscode-editor-foreground)` (adapting automatically to the editor's
current color theme), and gate boxes get theme-blending translucent
(`rgba(...)`) fills instead of a solid, theme-blind pastel color that
only looks right against a white page. Any `.setFill`/`.setStroke` call
elsewhere in this file is therefore just an internal *marker*, read back
out here -- not a literal final color. -/
def elementToThemedHtml (e : Svg.Element frame) : ProofWidgets.Html :=
  match e.shape with
  | .text pos content size =>
    let (x, y) := pos.toPixels
    .element "text"
      #[("x", x), ("y", y), ("font-size", size.toPixels),
        ("pointer-events", "none"), ("text-anchor", "middle"), ("dominant-baseline", "central"),
        ("fill", "var(--vscode-editor-foreground, #333)")]
      #[.text content]
  | .circle _ _ =>
    let (_, attrs) := e.shape.toHtmlData
    .element "circle" (attrs.push ("fill", "var(--vscode-editor-foreground, #888)")) #[]
  | .line _ _ | .polyline _ | .path _ | .rect _ _ _ =>
    let (tag, attrs) := e.shape.toHtmlData
    let idAttr : Array (String × Json) := (e.id.map (fun i => #[(("id" : String), (i : Json))])).getD #[]
    match e.fillColor with
    | none =>
      -- no fill was ever set -- this is a wire (or an "L"/"A"-only path)
      .element tag (attrs ++ (#[("fill", "none"),
        ("stroke", "var(--vscode-editor-foreground, #888)"), ("stroke-width", 2)] : Array (String × Json))) #[]
    | some c =>
      -- a box or gate symbol; `c` is just an internal marker telling us
      -- which translucent, theme-blending tint to actually use
      let fillCss :=
        if c.r == blockMarker.r ∧ c.b == blockMarker.b then "rgba(100, 150, 230, 0.28)"
        else "rgba(220, 165, 70, 0.28)"  -- primMarker (primitive gates)
      let selected := e.strokeColor.any (fun c => c.r == 1.0 ∧ c.g == 1.0 ∧ c.b == 0.0)
      let strokeCss := if selected then "var(--vscode-focusBorder, orange)"
        else "var(--vscode-editor-foreground, #888)"
      let strokeW : Nat := if selected then 3 else 1
      .element tag (attrs ++ (#[("fill", fillCss), ("stroke", strokeCss),
        ("stroke-width", strokeW)] : Array (String × Json)) ++ idAttr) #[]
  | _ => e.toHtml

/-- Like `Svg.toHtml`, but emits a `viewBox` and `width="100%"` instead of
fixed pixel dimensions (so the diagram scales down to fit its container,
e.g. a narrow InfoView panel, instead of being clipped/needing to
scroll), and renders every element through `elementToThemedHtml` instead
of `Element.toHtml` for theme-adaptive colors. -/
def svgToResponsiveHtml (d : Schematic.Drawing) (svg : Svg frame) : ProofWidgets.Html :=
  Html.element "svg"
    #[("xmlns", "http://www.w3.org/2000/svg"), ("version", "1.1"),
      ("viewBox", s!"0 0 {d.width} {d.height}"),
      ("width", "100%"),
      ("style", Lean.Json.mkObj
        [("maxWidth", "100%"), ("height", "auto"), ("display", "block")])]
    (svg.elements.map elementToThemedHtml)

/-- Index paths are the navigation keys; names are display-only and may repeat. -/
def crumbs (root : Block) (path : List Nat) : List (List Nat × String) :=
  let rec walk (b : Block) (rev : List Nat) : List Nat → List (List Nat × String)
    | [] => [(rev.reverse, b.name)]
    | i :: rest => (rev.reverse, b.name) :: ((b.children[i]?).map
      (fun child => walk child (i :: rev) rest)).getD []
  walk root [] path

private def xmlEscape (s : String) :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

/-- Serialize the static SVG subset emitted by `elementToThemedHtml`. Use fixed
colors in the file: it must remain readable without editor CSS variables. -/
private partial def staticXml : ProofWidgets.Html → String
  | .text s => xmlEscape s
  | .component .. => ""
  | .element tag attrs children => Id.run do
    let mut s := "<" ++ tag
    for (k,v) in attrs do
      if k == "id" then continue
      let value := v.getStr?.toOption.getD v.compress
      let value := if value.startsWith "var(" then "#333" else value
      s := s ++ s!" {k}=\"{xmlEscape value}\""
    return s ++ ">" ++ String.join (children.toList.map staticXml) ++ s!"</{tag}>"

private def imageXml (d : Schematic.Drawing) (elements : Array (Svg.Element frame)) :=
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{d.width}\" height=\"{d.height}\" viewBox=\"0 0 {d.width} {d.height}\" font-family=\"sans-serif\"><rect width=\"100%\" height=\"100%\" fill=\"white\"/>" ++
  String.join (elements.toList.map fun e => staticXml (elementToThemedHtml e)) ++ "</svg>"

/-- Export exactly one hierarchy level, without navigation controls. -/
def circuitSvg (c : Circuit × Block) (path : List Nat := []) : String :=
  let st : CircuitVizState := { circuit := c.1, root := c.2, title := c.2.name, path }
  let d := diagram st
  imageXml d (renderDrawing {st with path := []} d).elements

/-- A clickable "Save SVG" link that only navigates (e.g. `data:` URIs) does
nothing in VS Code's webview: it restricts navigation to a small allowlist
of schemes and silently drops anything else, with no error shown. There is
also no sanctioned way for widget JS to write a local file directly. So
instead we expose the raw SVG source in a read-only `<textarea>`: the user
copies it out and pastes it into a `.svg` file, which works with zero
special permissions.

`renderHtml` wraps every `.text` node in a React `Fragment`; most host
elements render a `Fragment` child transparently, but `<textarea>` has
special-cased logic that expects a *raw string* child and otherwise falls
back to stringifying it (`[object Object]`, from the `Fragment` object) --
so the SVG source must be passed as the `defaultValue` *attribute*
(a plain JSON string, not a child) instead. -/
def savePanel (name xml : String) : ProofWidgets.Html :=
  .element "details" #[] #[
    .element "summary" #[("className", "pointer")] #[.text s!"Save {name}.svg"],
    .element "div" #[] #[.text "Select all, copy, then paste into a .svg file:"],
    .element "textarea" #[("readOnly", true), ("wrap", "off"), ("defaultValue", xml),
      ("style", Lean.Json.mkObj [("width", "100%"), ("height", "8em")])] #[]]

def panel (d : Schematic.Drawing) (st : CircuitVizState) (svg : Svg frame) : ProofWidgets.Html := Id.run do
  let mut links := #[]
  for (path,name) in crumbs st.root st.path do
    unless links.isEmpty do links := links.push (.text " › ")
    if path == st.path then
      links := links.push (.element "strong" #[("aria-current", "location")] #[.text name])
    else
      links := links.push (.element "button" #[("type", "button"), ("className", "pointer"),
        ("id", s!"crumb:{encodePath path}")] #[.text name])
  -- Navigating back up a level is just clicking the parent breadcrumb above
  -- -- no separate "up" button needed.
  return .element "div" #[] #[.element "nav" #[("aria-label", "Circuit hierarchy")] links,
    svgToResponsiveHtml d svg,
    savePanel (resolveBlock st.root st.path).name (imageXml d svg.elements)]

/-- A copy of `ProofWidgets.Svg.InteractiveSvg.serverRpcMethod`, specialized
to `CircuitVizState`, that renders with `svgToResponsiveHtml` instead of
`Svg.toHtml` -- otherwise every click *after* the very first render would
revert to a fixed-pixel-size (non-responsive) diagram, since the generic
method hardcodes `svg.toHtml`. -/
def circuitServerRpcMethod (params : UpdateParams CircuitVizState) :
    RequestM (RequestTask (UpdateResult CircuitVizState)) := do
  let isvg := circuitIsvg
  let Δt := (params.elapsed - params.state.time) / params.actions.size.toFloat
  let idToData : Std.HashMap String Json := Std.HashMap.ofList params.state.idToData
  let mut time := params.state.time
  let mut state := params.state.state
  let mut selected := params.state.selected
  let getData := fun (α : Type) [FromJson α] =>
    (do
      let id ← selected
      let data ← idToData[id]?
      match fromJson? (α := α) data with
      | .error _ => none
      | .ok val => some val : Option α)
  let mouseStart := params.state.mousePos.map fun (i, j) => ((i, j) : Svg.Point isvg.frame)
  let mouseEnd := params.mousePos.map fun (x, y) => (floatToInt x, floatToInt y)
  for action in params.actions do
    state := isvg.update time Δt action mouseStart mouseEnd selected getData state
    if action.kind == .mousedown then
      selected := action.id
    if action.kind == .mouseup then
      selected := none
    time := time + Δt
  let drawing := diagram state
  let mut svg := renderDrawing state drawing
  let svgState : SvgState CircuitVizState :=
    { state := state, time := params.elapsed, selected := selected,
      mousePos := mouseEnd.map (·.toPixels), idToData := svg.idToDataList }
  if let some id := selected then
    if let some idx := svg.idToIdx[id]? then
      svg := { elements := svg.elements.modify idx fun e => e.setStroke (1., 1., 0.) (.px 5) }
  return RequestTask.pure {
    html := panel drawing state svg,
    state := svgState,
    callbackTime := none
  }

@[widget_module]
def CircuitSvgWidget : Component (UpdateResult CircuitVizState) where
  javascript := include_str ".." / ".lake" / "packages" / "proofwidgets" / "widget" / "js" / "interactiveSvg.js"

/-- Build the initial `Html`+state for displaying `circuit`/`root` under
the given title, suitable for `#html`. -/
def showCircuit (title : String) (circuit : Circuit) (root : Block) : ProofWidgets.Html :=
  let st : CircuitVizState := { title, circuit, root }
  let drawing := diagram st
  let svg := renderDrawing st drawing
  jsx%{
    <details «open»={true}>
      <summary className="mv2 pointer">{.text s!"Circuit: {title}"}</summary>
      <CircuitSvgWidget
        html={panel drawing st svg}
        state={({ state := st, time := 0, selected := none, mousePos := none,
                   idToData := svg.idToDataList } : SvgState CircuitVizState)}/>
    </details>
  }

end Circuitry

open Lean Server RequestM

/-- The client-side `interactiveSvg.js` widget bundled with ProofWidgets4
has its RPC method name (`"updateSvg"`) baked in at build time, so our
server-side handler *must* be declared with exactly this unqualified
name (not e.g. `Circuitry.updateSvg`) for clicks to actually reach it. -/
@[server_rpc_method]
def updateSvg (params : ProofWidgets.Svg.UpdateParams Circuitry.CircuitVizState) :
    RequestM (RequestTask (ProofWidgets.Svg.UpdateResult Circuitry.CircuitVizState)) :=
  Circuitry.circuitServerRpcMethod params

/-- `#visualize myCircuitAndRoot` displays an interactive, drill-down
diagram of a `Circuit × Block` value (e.g. the result of `buildCircuit`),
titled after the root block's name. Click a block to drill into its
definition; click a breadcrumb above the diagram to go back. -/
macro "#visualize " t:term : command =>
  `(#html Circuitry.showCircuit ($t).2.name ($t).1 ($t).2)
