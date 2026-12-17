import Circuitry.Layout
import Circuitry.WireRouting

namespace Circuitry.Schematic

structure Box where
  item : PlacedItem
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  /-- The box's *own* width, before being stretched to match the widest box
  in its column (`width`, used for layout/wire routing -- every box in a
  column shares one right edge so wires meet it cleanly). Blocks should
  fill the stretched width (it's just their rectangle), but a primitive
  gate's hand-drawn symbol (see `primitiveSymbol`) must keep its own
  natural proportions instead of visibly stretching -- any leftover gap
  up to `width` is just a plain wire stub, drawn the same as any other
  inter-column connection. -/
  symbolWidth : Nat
  centeredOutput : Bool := false
  deriving Inhabited

private def pinCount (p : Item) := max 1 (max p.inputs.length p.outputs.length)

def inputOffset (p : Item) (i : Nat) := 32 * (i + 1 + (pinCount p - p.inputs.length)/2)
def outputOffset (p : Item) (i : Nat) := 16 + 32 * (i + (pinCount p - p.outputs.length + 1)/2)

structure Segment where
  net : Wire
  a : Px
  b : Px
  deriving Inhabited

structure Drawing where
  boxes : Array Box := #[]
  segments : Array Segment := #[]
  dots : Array Px := #[]
  labels : Array (String × Px) := #[]
  width : Nat := 0
  height : Nat := 0
  deriving Inhabited

private def line (d : Drawing) (net : Wire) (a b : Px) : Drawing :=
  if a == b then d else {d with segments := d.segments.push ⟨net,a,b⟩}

/-- Route each inter-column channel as a set of signal trees, not independent
point-to-point edges. Each signal owns a vertical spine. At a column boundary
outgoing and incoming pins occupy different phases of the 32px grid, so their
horizontal stubs cannot coincide. Feedthroughs use exclusive tracks below the
boxes. Identical-signal fanout shares copper and is marked with junction dots. -/
def draw (inputs outputs : List Wire) (items : Array Item)
    (wireNames : List (Wire × String) := []) : Drawing := Id.run do
  let names := Std.HashMap.ofList wireNames
  let labelRadius (s : String) := 7*s.length + 8
  let (placed, _) := layoutItems inputs items
  let last := placed.foldl (fun m p => max m p.col) 0 + 1
  let mut d : Drawing := {}
  let mut src : Std.HashMap Wire (Nat × Nat) := {}
  let mut sinks : Array (Wire × Nat × Nat) := #[]
  let mut colWidths := Array.replicate (last+1) 0
  let mut bottom := 32
  for (w,i) in inputs.zipIdx do
    let y := 48 + 32*i
    src := src.insert w (0,y)
    bottom := max bottom (y+24)
  for col in [1:last] do
    let mut top := 32
    for p in (placed.filter (·.col == col)).qsort (fun a b => a.row < b.row) do
      let pins := pinCount p.toItem
      let height := 32 * pins + 32
      let minWidth := if !p.isBlock && ["AND", "OR"].contains p.name then 120 else 92
      let width := max minWidth (10 * p.name.length + 24)
      colWidths := colWidths.set! col (max width colWidths[col]!)
      d := {d with boxes := d.boxes.push {item := p, x := 0, y := top, width, symbolWidth := width, height}}
      for (w,i) in p.inputs.zipIdx do
        sinks := sinks.push (w,col,top + inputOffset p.toItem i)
      for (w,i) in p.outputs.zipIdx do
        src := src.insert w (col,top + outputOffset p.toItem i)
      top := top + height + 32
    bottom := max bottom top
  for (w,i) in outputs.zipIdx do
    sinks := sinks.push (w,last,64 + 32*i)
    bottom := max bottom (88+32*i)
  -- Align primary inputs with their first-column pins when the destination
  -- row is theirs exclusively. Otherwise keep the disjoint source phase.
  for (w,i) in inputs.zipIdx do
    let y := 64 + 32*i
    if sinks.any (· == (w,1,y)) && !sinks.any (fun (n,c,r) => n != w && c == 1 && r == y) then
      src := src.insert w (0,y)
  for i in [:d.boxes.size] do
    let b := d.boxes[i]!
    if !b.item.isBlock then
      if let [w] := b.item.outputs then
        let y := b.y + b.height/2
        unless sinks.any (fun (n,c,r) => n != w && c == b.item.col+1 && r == y) do
          src := src.insert w (b.item.col,y)
          d := {d with boxes := d.boxes.set! i {b with centeredOutput := true}}
  let nets := (sinks.toList.map Prod.fst).eraseDups
  let mut ends : Std.HashMap Wire Nat := {}
  for (w,c,_) in sinks do ends := ends.insert w (max c (ends.getD w 0))
  let mut lanes : Std.HashMap Wire Nat := {}
  for w in nets do
    if let some (s,_) := src[w]? then
      if s+1 < ends.getD w 0 then lanes := lanes.insert w (bottom+16+16*lanes.size)
  let margin (ws : List Wire) := ws.foldl (fun m w => max m (labelRadius (names.getD w ""))) 48
  let mut x := margin inputs
  for col in [0:last] do
    let right := x + colWidths[col]!
    let active := nets.filter fun w => (src[w]?.any (fun p => p.1 ≤ col)) && col < ends.getD w 0
    let internal := active.filter fun w => col != 0 && (src[w]!).1 == col && names.contains w && !outputs.contains w
    let room := internal.foldl (fun m w => max m (2*labelRadius names[w]!)) 0
    for w in internal do
      d := {d with labels := d.labels.push (names[w]!,(right+room/2,(src[w]!).2))}
    let next := right + room + 48 + 16 * active.length
    for (w,k) in active.zipIdx do
      let (s,sy) := src[w]!
      let y := if s == col then sy else lanes.getD w 0
      let mut ys := (sinks.filter fun (n,c,_) => n == w && c == col+1).map (·.2.2)
      if col+1 < ends.getD w 0 then ys := ys.push (lanes.getD w 0)
      let spine := right + room + 24 + 16*k
      d := line d w (right,y) (spine,y)
      let lo := ys.foldl min y
      let hi := ys.foldl max y
      d := line d w (spine,lo) (spine,hi)
      if (lo < y && y < hi) || (ys.contains y && lo != hi) then d := {d with dots := d.dots.push (spine,y)}
      for dy in ys do
        d := line d w (spine,dy) (next,dy)
        if lo < dy && dy < hi then d := {d with dots := d.dots.push (spine,dy)}
      if s < col then d := line d w (x,y) (right,y)
    if col == 0 then
      for (w,i) in inputs.zipIdx do d := {d with labels := d.labels.push (names.getD w s!"in{i}",(x,(src.getD w (0,48+32*i)).2))}
    d := {d with boxes := d.boxes.map fun b => if b.item.col == col then
      {b with x, width := colWidths[col]!} else b}
    x := next
  for (w,i) in outputs.zipIdx do d := {d with labels := d.labels.push (names.getD w s!"out{i}",(x,64+32*i))}
  return {d with width := x+margin outputs, height := bottom+32+16*lanes.size}

end Circuitry.Schematic
