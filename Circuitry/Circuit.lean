import Circuitry.Gate

/-!
A `Circuit` is represented as a *straight-line program* (a topologically
sorted netlist): a fixed number of primary inputs, followed by an array of
gates, each of which reads *earlier* wires only (inputs or previously
defined gates).  This acyclic-by-construction representation makes
evaluation a simple left fold and makes inductive proofs of correctness
easy.

Wire indices are global:
* `0 .. numInputs - 1` refer to primary inputs;
* `numInputs .. numInputs + gates.size - 1` refer to gate outputs, in
  order (gate `i` lives at wire index `numInputs + i`).
-/

namespace Circuitry

open Lean (ToJson FromJson)

/-- A wire index. -/
abbrev Wire := Nat

/-- One gate in the netlist: a primitive, and the wires feeding into it. -/
structure Gate where
  prim : Prim
  ins  : List Wire
  deriving Repr, Inhabited, ToJson, FromJson

/-- A combinational Boolean circuit. -/
structure Circuit where
  /-- number of primary inputs -/
  numInputs : Nat
  /-- the netlist, in topological order -/
  gates : Array Gate
  /-- which wires are exposed as circuit outputs, in order -/
  outputs : Array Wire
  deriving Repr, Inhabited, ToJson, FromJson

namespace Circuit

/-- Total number of wires (inputs + internal gates). -/
def numWires (c : Circuit) : Nat := c.numInputs + c.gates.size

/-- Number of primitive netlist entries (gates), i.e. the circuit's size. -/
def size (c : Circuit) : Nat := c.gates.size

/-- Evaluate all wires of the circuit given values for the primary inputs.
Returns an array of length `c.numWires` with the value of every wire.
Out-of-range reads (e.g. a gate referencing a wire that doesn't exist yet)
default to `false`, keeping this function total. -/
def evalWires (c : Circuit) (input : Array Bool) : Array Bool := Id.run do
  let mut wires : Array Bool := Array.ofFn (n := c.numInputs) (fun i => input.getD i false)
  for g in c.gates do
    let insVals := g.ins.map (fun i => wires.getD i false)
    wires := wires.push (g.prim.eval insVals)
  return wires

/-- Evaluate the circuit's declared outputs. -/
def eval (c : Circuit) (input : Array Bool) : Array Bool :=
  let wires := c.evalWires input
  c.outputs.map (fun i => wires.getD i false)

/-- A circuit is well-formed if every gate only refers to *earlier* wires
(no self-reference/forward-reference, which would make it non-combinational
or ill-defined), and all declared outputs refer to existing wires. -/
def WellFormed (c : Circuit) : Prop :=
  (∀ i, (h : i < c.gates.size) → ∀ j ∈ (c.gates[i]'h).ins, j < c.numInputs + i) ∧
  (∀ j ∈ c.outputs, j < c.numWires)

end Circuit

end Circuitry
