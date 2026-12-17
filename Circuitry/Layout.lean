import Circuitry.Builder

/-!
Pure, server-side helper functions used to lay out a `Circuit`/`Block`
hierarchy for visualization: resolving a drill-down path to a `Block`,
listing its immediate children (a mix of named sub-blocks and raw
primitive gates), and assigning simple grid coordinates for drawing.
-/

namespace Circuitry

/-- Look up the sub-`Block` reached by following a path of child indices
starting from `root` (`[]` = `root` itself). Out-of-range indices are
ignored (the walk just stops there), keeping this total. -/
def resolveBlock (root : Block) : List Nat → Block
  | [] => root
  | i :: rest =>
    match root.children[i]? with
    | some child => resolveBlock child rest
    | none => root

/-- One item at a given hierarchy level: either a single primitive gate,
or a named child block (to be drilled into). -/
structure Item where
  isBlock  : Bool
  name     : String
  inputs   : List Wire
  outputs  : List Wire
  childIdx : Nat   -- index into the parent's `children` array (if `isBlock`)
  deriving Inhabited

/-- List the immediate contents of `b` in topological (gate-index) order:
whenever a range of gates is covered by a child block, it is shown as one
collapsed `Item`; any gate not covered by a child block is shown
individually. -/
def blockItems (c : Circuit) (b : Block) : Array Item := Id.run do
  let mut items : Array Item := #[]
  let mut i := b.gateLo
  let mut childIdx := 0
  while i < b.gateHi do
    match b.children[childIdx]? with
    | some child =>
      if child.gateLo = i then
        items := items.push
          { isBlock := true, name := child.name, inputs := child.inputs,
            outputs := child.outputs, childIdx }
        i := child.gateHi
        childIdx := childIdx + 1
      else
        match c.gates[i]? with
        | some g =>
          items := items.push
            { isBlock := false, name := g.prim.name, inputs := g.ins,
              outputs := [c.numInputs + i], childIdx := 0 }
          i := i + 1
        | none => i := i + 1
    | none =>
      match c.gates[i]? with
      | some g =>
        items := items.push
          { isBlock := false, name := g.prim.name, inputs := g.ins,
            outputs := [c.numInputs + i], childIdx := 0 }
        i := i + 1
      | none => i := i + 1
  return items

/-- Longest-path depth of every wire (`0` for primary inputs), used purely
to lay out the diagram left-to-right. *Global* over the whole flat
netlist -- not suitable for laying out a single collapsed hierarchy level
(see `localDepths`), since e.g. a block whose internals are 3 gates deep
would end up 3 columns away from its own inputs even though, collapsed,
it's just one box one hop away. -/
def Circuit.wireDepths (c : Circuit) : Array Nat := Id.run do
  let mut depths : Array Nat := Array.replicate c.numInputs 0
  for g in c.gates do
    let d := g.ins.foldl (fun acc i => max acc (depths.getD i 0 + 1)) 0
    depths := depths.push d
  return depths

/-- Longest-path depth of every wire **local to one collapsed hierarchy
level**: `levelInputs` (a block's own declared inputs -- *not* the whole
circuit's primary inputs, unless we happen to be at the root) count as
depth `0`, and every `item`'s depth is `1 + max` depth of its inputs,
treating each item (even a collapsed multi-gate block) as a single
atomic hop. This is what makes a collapsed block sit directly adjacent to
whatever it depends on, instead of inheriting the depth its *internals*
would have had if fully expanded. -/
def localDepths (levelInputs : List Wire) (items : Array Item) : Std.HashMap Wire Nat := Id.run do
  let mut depth : Std.HashMap Wire Nat := {}
  for w in levelInputs do
    depth := depth.insert w 0
  for it in items do
    let d := it.inputs.foldl (fun acc w => max acc (depth.getD w 0 + 1)) 1
    for o in it.outputs do
      depth := depth.insert o d
  return depth

/-- A laid-out item, with an assigned `(col, row)` grid position. -/
structure PlacedItem extends Item where
  col : Nat
  row : Nat
  deriving Inhabited

/-- Lay out items using the standard **layered graph drawing** approach
(Sugiyama, Tagawa & Toda 1981 -- the algorithm underlying `graphviz dot`'s
hierarchical layout), specialized to our already-topologically-sorted
netlist, treating each item as a single atomic node (see `localDepths`):

1. **Ranking** (the column/x-coordinate): the item's local depth.
2. **Ordering** (the row/y-coordinate, to minimize edge crossings): a
   barycenter sweep -- process columns left to right; within each column,
   sort items by the average row of the wires feeding into them (already
   placed, since inputs always come from earlier columns), then assign
   rows `0, 1, 2, ...` in that sorted order. This tends to keep connected
   items horizontally aligned and pulls apart unrelated ones, which is
   exactly the well-known barycenter heuristic used for this problem.

Returns the placed items together with the local depth map used (so
callers can reuse it, e.g. to route wires for "foreign" inputs/outputs
consistently). -/
def layoutItems (levelInputs : List Wire) (items : Array Item) :
    Array PlacedItem × Std.HashMap Wire Nat := Id.run do
  let depth := localDepths levelInputs items
  -- seed every level input's row with its pin index (fixed, as drawn)
  let mut wireRow : Std.HashMap Wire Float := {}
  for (idx, w) in (List.range levelInputs.length).zip levelInputs do
    wireRow := wireRow.insert w idx.toFloat
  let itemCol : Array Nat := items.map (fun it =>
    it.inputs.foldl (fun acc w => max acc (depth.getD w 0 + 1)) 1)
  let maxCol := itemCol.foldl max 0
  let mut result : Array PlacedItem := items.map (fun it => { it with col := 0, row := 0 })
  for col in [0:maxCol + 1] do
    let idxs := (List.range items.size).filter (fun i => itemCol[i]! == col)
    -- barycenter = average row of each item's already-placed input wires
    let withBary := idxs.map (fun i =>
      let it := items[i]!
      let rows := it.inputs.filterMap (fun w => wireRow[w]?)
      let avg := if rows.isEmpty then i.toFloat else (rows.foldl (· + ·) 0) / rows.length.toFloat
      (i, avg))
    let sorted := (withBary.toArray.qsort (fun a b => a.2 < b.2)).toList
    for (rowIdx, (i, _)) in (List.range sorted.length).zip sorted do
      result := result.set! i { items[i]! with col, row := rowIdx }
      for o in items[i]!.outputs do
        wireRow := wireRow.insert o rowIdx.toFloat
  return (result, depth)

end Circuitry
