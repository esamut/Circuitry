import Circuitry.Circuit

/-!
A small monadic circuit builder.  Instead of writing netlists by hand, you
write ordinary Lean code that allocates gates imperatively; `CircuitM`
threads the growing netlist through, and also records a *hierarchy* of
named "blocks" (sub-circuit instantiations) purely as metadata for
visualization/exploration (point 4 of the spec): the flat netlist is all
that's needed for evaluation/proofs, the block tree is extra information
for humans (and ProofWidgets) describing *how* the netlist was built.
-/

namespace Circuitry

open Lean (ToJson FromJson)

/-- A node in the block hierarchy tree, recording that some named
sub-generator (e.g. "FullAdder", "RippleCarryAdder") was invoked on a
given range of gates with given input/output wires. Children record
nested sub-blocks (e.g. a ripple-carry adder's full adders). -/
structure Block where
  name     : String
  inputs   : List Wire
  outputs  : List Wire
  gateLo   : Nat  -- first gate index (inclusive) belonging to this block
  gateHi   : Nat  -- last gate index (exclusive)
  children : Array Block := #[]
  /-- Optional net labels, stored once on the root block. -/
  wireNames : List (Wire × String) := []
  deriving Inhabited, Repr, ToJson, FromJson

structure BuilderState where
  numInputs : Nat
  gates     : Array Gate := #[]
  wireNames : List (Wire × String) := []
  /-- stack of block-children-so-far, innermost block last; the outermost
  "root" level is `stack[0]!`. -/
  stack     : Array (Array Block) := #[#[]]
  deriving Inhabited

abbrev CircuitM := StateM BuilderState

/-- Label an input, intermediate, or output net without changing its value.
The last name wins; an empty string clears the name. -/
def nameWire (w : Wire) (name : String) : CircuitM Unit := modify fun s =>
  let rest := s.wireNames.filter (·.1 != w)
  {s with wireNames := if name.isEmpty then rest else (w,name) :: rest}

/-- The primary input wires `0, 1, ..., numInputs - 1`. -/
def allInputs : CircuitM (List Wire) := do
  let s ← get
  return List.range s.numInputs

/-- Name primary inputs `0, 1, ...` in order, e.g.
`nameInputs ["a", "b", "cin"]`. Fewer names than inputs is fine (the rest
keep their default `inN` display name); extra names are ignored. -/
def nameInputs (names : List String) : CircuitM Unit :=
  (names.zipIdx.forM) fun (name, i) => nameWire i name

/-- Name `ws` (typically a build function's returned output wires)
`names[0], names[1], ...` in order -- see `nameInputs`. -/
def nameOutputs (names : List String) (ws : List Wire) : CircuitM Unit :=
  (names.zip ws).forM fun (name, w) => nameWire w name

/-- Low-level: append one gate, returning its wire index. -/
def newGate (prim : Prim) (ins : List Wire) : CircuitM Wire := do
  let s ← get
  let idx := s.numInputs + s.gates.size
  set { s with gates := s.gates.push ⟨prim, ins⟩ }
  return idx

def mkConst (b : Bool) : CircuitM Wire := newGate (.const b) []
def mkBuf (a : Wire) : CircuitM Wire := newGate .buf [a]
def mkNot (a : Wire) : CircuitM Wire := newGate .not [a]
def mkAndN (as : List Wire) : CircuitM Wire := newGate .and as
def mkOrN (as : List Wire) : CircuitM Wire := newGate .or as
def mkAnd (a b : Wire) : CircuitM Wire := mkAndN [a, b]
def mkOr (a b : Wire) : CircuitM Wire := mkOrN [a, b]

/-- Run `build`, then wrap every gate it allocated into a named `Block`
recorded in the enclosing scope's hierarchy. `outputs` extracts the wires
that should count as this block's outputs (for display) from the builder's
result. -/
def withBlock {α} (name : String) (inputs : List Wire) (outputs : α → List Wire)
    (build : CircuitM α) : CircuitM α := do
  let s0 ← get
  let gateLo := s0.gates.size
  set { s0 with stack := s0.stack.push #[] }
  let a ← build
  let s1 ← get
  let gateHi := s1.gates.size
  let children := s1.stack.back!
  let poppedStack := s1.stack.pop
  let block : Block :=
    { name, inputs, outputs := outputs a, gateLo, gateHi, children }
  let newTop := poppedStack.back!.push block
  set { s1 with stack := poppedStack.pop.push newTop }
  return a

/-- Finish building: given the number of primary inputs and a builder
action (fed the primary input wires) producing the output wires, run it
and package the result as a `Circuit` together with the top-level `Block`
hierarchy (as a synthetic root block named `name`). -/
def buildCircuit (name : String) (numInputs : Nat) (build : List Wire → CircuitM (List Wire)) :
    Circuit × Block :=
  let init : BuilderState := { numInputs }
  let (outs, final) :=
    (withBlock name (List.range numInputs) id (build (List.range numInputs))).run init
  let root := { final.stack[0]!.back! with wireNames := final.wireNames }
  let circuit : Circuit := { numInputs, gates := final.gates, outputs := outs.toArray }
  (circuit, root)

end Circuitry
