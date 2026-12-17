import Circuitry.Correctness
import Circuitry.Viz

/-!
End-to-end demonstration of the whole library:

1. **Build circuits** out of AND/OR/NOT gates (`rippleCarryAdder`,
   `adderSubtractor`, a 4-to-1 multiplexer).
2. **Define your own gates/blocks** (`XOR`, `MUX2`, `FullAdder`, ... in
   `Circuitry.Derived` / `Circuitry.Generators`) -- and check their
   truth tables.
3. **Visualize** concrete circuits interactively (`#visualize`).
4. **Explore** the block hierarchy by clicking (handled generically by
   `Circuitry.Viz`, works for *any* circuit built with this library,
   including your own custom gates).
5. **Interpret and prove**: see `Circuitry.Correctness` for the fully
   mechanized proof that a concrete 3-bit adder correctly computes signed
   addition on `[-4, 3]` (reproduced here with a couple of extra sanity
   checks).
-/

namespace Circuitry.Examples

open Circuitry

/-! ### 1. Building circuits -/

/-- A concrete 3-bit ripple-carry adder circuit (inputs: `a0 a1 a2 b0 b1
b2 cin`, outputs: `s0 s1 s2 cout`), with its block hierarchy, ready to be
visualized and evaluated.

Inputs/outputs are named with `nameInputs`/`nameOutputs` (wrapping the
underlying per-wire `nameWire`) purely for the diagram: these names show
up on the widget in place of the default `in0`/`out0` labels, and have no
effect on evaluation/proofs. -/
def adder3 : Circuit × Block :=
  buildCircuit "Adder3" 7 (fun ins => do
    nameInputs ["a0", "a1", "a2", "b0", "b1", "b2", "cin"]
    let as := ins.take 3
    let bs := (ins.drop 3).take 3
    let cin := ins.getLastD 0
    let (ss, cout) ← rippleCarryAdder as bs cin
    nameOutputs ["s0", "s1", "s2", "cout"] (ss ++ [cout])
    return ss ++ [cout])

/-- A wider, 4-bit ripple-carry adder, to show the generator scales. -/
def adder4 : Circuit × Block :=
  buildCircuit "Adder4" 9 (fun ins => do
    let as := ins.take 4
    let bs := (ins.drop 4).take 4
    let cin := ins.getLastD 0
    let (ss, cout) ← rippleCarryAdder as bs cin
    return ss ++ [cout])

/-- A 3-bit adder/subtractor (shared hardware, controlled by one `sub`
bit), demonstrating a slightly more interesting generator. -/
def addSub3 : Circuit × Block :=
  buildCircuit "AddSub3" 7 (fun ins => do
    let as := ins.take 3
    let bs := (ins.drop 3).take 3
    let sub := ins.getLastD 0
    let (ss, cout) ← adderSubtractor as bs sub
    return ss ++ [cout])

/-- A 4-to-1 multiplexer built from the generic `mkMuxTree` generator. -/
def mux4 : Circuit × Block :=
  buildCircuit "Mux4" 6 (fun ins => do
    let inputs := ins.take 4
    let sel := ins.drop 4
    let out ← mkMuxTree inputs sel
    return [out])

/-! ### 2. Checking a user-defined gate's truth table by brute force -/

/-- A tiny circuit that is *just* our hand-defined `XOR` gate (built from
AND/OR/NOT in `Circuitry.Derived`), to sanity-check its truth table. -/
def xorGateCircuit : Circuit × Block :=
  buildCircuit "XorGate" 2 (fun ins => do
    let out ← mkXor (ins.getD 0 0) (ins.getD 1 0)
    return [out])

example : xorGateCircuit.1.eval #[false, false] = #[false] := by native_decide
example : xorGateCircuit.1.eval #[false, true]  = #[true]  := by native_decide
example : xorGateCircuit.1.eval #[true, false]  = #[true]  := by native_decide
example : xorGateCircuit.1.eval #[true, true]   = #[false] := by native_decide

/-! ### 3 & 4. Visualize + explore interactively

Run these in an editor with the Lean/ProofWidgets InfoView (e.g. VS Code)
to see and click through the diagrams. Clicking a blue box (a named
block, e.g. `FullAdder`) drills into its definition (its half adders,
down to raw AND/OR/NOT gates); click a breadcrumb above the diagram to go
back out. -/

#visualize adder3
#visualize adder4
#visualize addSub3
#visualize mux4
#visualize xorGateCircuit

/-! ### 5. Interpreting outputs as numbers and proving correctness

See `Circuitry.Correctness` for the main theorems. A couple of
concrete sanity checks here, using the library's `adder3`-style circuit
built the same way as `Circuitry.rcaCircuit 3`: -/

#eval (adder3.1.eval #[true,true,false, true,false,false, false]).toList
  -- a = bits [1,1,0] = 3 (unsigned) / 3 (signed), b = 1, cin = 0 → 4 = 100₂ with carry

example :
    let out := (adder3.1.eval #[true,true,false, true,false,false, false]).toList
    bitsToNat (out.take 3) + 2 * (if out.getLastD false then 1 else 0) = 3 + 1 := by
  native_decide

end Circuitry.Examples
