/-!
Turning a set of axis-aligned ("Manhattan") wire paths into SVG path data
that visually breaks one wire with a small semicircular "jumper" hop
wherever it crosses another, unrelated wire -- the standard schematic
convention for showing that two crossing lines do *not* connect.

This module works purely in integer pixel coordinates and is independent
of `ProofWidgets`/`Svg`, so it's easy to test on its own.
-/

namespace Circuitry

abbrev Px := Int × Int

/-- A wire is a polyline given as a sequence of points; by construction
(see `Circuitry.elbowWire`/`routeWire`) every consecutive pair is
either perfectly horizontal or perfectly vertical. -/
abbrev WirePath := Array Px

/-- Radius (in pixels) of the little "hop" bump drawn over a crossing. -/
def hopRadius : Int := 6

/-- Do segments `(a1,a2)` (horizontal) and `(b1,b2)` (vertical) cross at a
point *strictly interior* to both (i.e. not just touching at an
endpoint -- shared endpoints are legitimate junctions/fan-outs, not
crossings)? If so, return the crossing point. -/
def hCrossV (a1 a2 b1 b2 : Px) : Option Px :=
  let y := a1.2
  let (xlo, xhi) := (min a1.1 a2.1, max a1.1 a2.1)
  let x := b1.1
  let (ylo, yhi) := (min b1.2 b2.2, max b1.2 b2.2)
  if xlo < x ∧ x < xhi ∧ ylo < y ∧ y < yhi then some (x, y) else none

/-- All crossing points between (the segments of) two wires. Only
considers horizontal-vs-vertical segment pairs, which is all that occurs
in our Manhattan-routed wires; two parallel (both horizontal or both
vertical) segments are either disjoint or overlapping, and we don't
attempt to draw hops for the (degenerate, and in practice unused)
overlapping case. -/
def crossings (w1 w2 : WirePath) : Array Px := Id.run do
  let mut out : Array Px := #[]
  for i in [0:w1.size - 1] do
    for j in [0:w2.size - 1] do
      let (a1, a2) := (w1[i]!, w1[i+1]!)
      let (b1, b2) := (w2[j]!, w2[j+1]!)
      let isHA := a1.2 == a2.2
      let isHB := b1.2 == b2.2
      if isHA ∧ !isHB then
        if let some p := hCrossV a1 a2 b1 b2 then out := out.push p
      else if !isHA ∧ isHB then
        if let some p := hCrossV b1 b2 a1 a2 then out := out.push p
  return out

/-- Render a wire path to SVG `path` data (`d` attribute), inserting a
small semicircular hop at each of `hops` (points known to lie on this
path, where some *other* wire crosses it). -/
def wirePathData (path : WirePath) (hops : Array Px) : String := Id.run do
  if path.size < 2 then return ""
  let mut d := s!"M {path[0]!.1} {path[0]!.2}"
  for i in [0:path.size - 1] do
    let (x1, y1) := path[i]!
    let (x2, y2) := path[i+1]!
    let horiz := y1 == y2
    -- hops on this particular segment, sorted by position along it
    let onSeg := hops.filter (fun (hx, hy) =>
      if horiz then hy == y1 ∧ min x1 x2 < hx ∧ hx < max x1 x2
      else hx == x1 ∧ min y1 y2 < hy ∧ hy < max y1 y2)
    let sorted := onSeg.qsort (fun p q => if horiz then p.1 < q.1 else p.2 < q.2)
    -- walk along the segment in its natural direction, emitting a
    -- straight line up to each hop, a small arc over it, then continuing
    let dir : Int := if horiz then (if x2 > x1 then 1 else -1) else (if y2 > y1 then 1 else -1)
    let sortedDir := if dir > 0 then sorted else sorted.reverse
    let mut curX := x1
    let mut curY := y1
    for (hx, hy) in sortedDir do
      let (preX, preY) := if horiz then (hx - dir * hopRadius, y1) else (x1, hy - dir * hopRadius)
      let (postX, postY) := if horiz then (hx + dir * hopRadius, y1) else (x1, hy + dir * hopRadius)
      d := d ++ s!" L {preX} {preY}"
      -- a small semicircular arc that bulges to one side, clearing the
      -- crossing wire entirely
      d := d ++ s!" A {hopRadius} {hopRadius} 0 0 1 {postX} {postY}"
      curX := postX
      curY := postY
    d := d ++ s!" L {x2} {y2}"
  return d

/-- Given all wires in a diagram, decide (deterministically: the
later-indexed wire yields) which wire gets the hop at each crossing, and
return each wire's final path data string. -/
def routeAllWires (wires : Array WirePath) : Array String := Id.run do
  let mut hopsFor : Array (Array Px) := wires.map (fun _ => #[])
  for i in [0:wires.size] do
    for j in [0:wires.size] do
      if i < j then
        let pts := crossings wires[i]! wires[j]!
        if pts.size > 0 then
          -- the later wire (`j`) hops over the earlier one (`i`)
          hopsFor := hopsFor.set! j (hopsFor[j]! ++ pts)
  return wires.mapIdx (fun i w => wirePathData w (hopsFor[i]!))

end Circuitry
