import Circuitry.Builder

/-!
Example of **defining your own gates**: everything below is built purely
out of the primitives `const/buf/not/and/or` via `CircuitM`, then wrapped
with `withBlock` so that it shows up in the visualizer as its own named
block (clicking on it reveals this definition, i.e. the gates inside).
-/

namespace Circuitry

/-- `NAND(a,b) = NOT(AND(a,b))`. -/
def mkNand (a b : Wire) : CircuitM Wire :=
  withBlock "NAND" [a, b] (fun w => [w]) do
    mkNot (← mkAnd a b)

/-- `NOR(a,b) = NOT(OR(a,b))`. -/
def mkNor (a b : Wire) : CircuitM Wire :=
  withBlock "NOR" [a, b] (fun w => [w]) do
    mkNot (← mkOr a b)

/-- `XOR(a,b) = (a OR b) AND NOT(a AND b)`, built from AND/OR/NOT only. -/
def mkXor (a b : Wire) : CircuitM Wire :=
  withBlock "XOR" [a, b] (fun w => [w]) do
    let o ← mkOr a b
    let n ← mkNand a b
    mkAnd o n

/-- `XNOR(a,b) = NOT(XOR(a,b))`. -/
def mkXnor (a b : Wire) : CircuitM Wire :=
  withBlock "XNOR" [a, b] (fun w => [w]) do
    mkNot (← mkXor a b)

/-- 2-to-1 multiplexer: `sel = 0 ↦ a`, `sel = 1 ↦ b`.
`MUX(a,b,sel) = (a AND NOT sel) OR (b AND sel)`. -/
def mkMux2 (a b sel : Wire) : CircuitM Wire :=
  withBlock "MUX2" [a, b, sel] (fun w => [w]) do
    let nsel ← mkNot sel
    let x ← mkAnd a nsel
    let y ← mkAnd b sel
    mkOr x y

end Circuitry
