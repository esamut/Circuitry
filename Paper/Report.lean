import Paper.Addition
import Circuitry.Viz

/-!
# Report: *Binary Circuits for Multi-Integer Addition: A Primer*

A single, readable place to see **what was proved** (`Paper.Addition`) and
**what the circuits look like** (`#visualize`), without wading
through the proof terms.

Every statement below is just a re-export of a theorem proved in
`Paper/Addition.lean` -- nothing here is re-proved, this file only exists
for readability. Every circuit visualized below is exactly the one the
nearby theorem talks about -- not a reconstruction.

Open this file in an editor with the Lean 4 / InfoView extension and look
at each `#visualize` output. Click any named block (e.g. `FullAdder`,
`HalfAdder`, `Ripple`) to drill into its definition down to the raw
AND/OR/NOT gates; click a breadcrumb above the diagram to go back.

Notation, matching the paper: bit lists / wire lists are **least-significant
bit first**. `n`, `m` are bit-widths; `B = Σ nₖ` is the total input bit
count across all operands of a multi-operand sum.
-/

namespace Paper.Report
open Circuitry Paper

/-! ## §1.1–1.2: two's complement and gate-count bookkeeping -/

/-- **Proposition 2.** Flipping the sign of a signed integer: bitwise
complement, then add one (as plain integers, not just mod `2ⁿ`). -/
theorem proposition2 (lo : List Bool) (sign : Bool) :
    -bitsToInt (lo ++ [sign]) = bitsToInt ((lo ++ [sign]).map (!·)) + 1 :=
  Paper.proposition2 lo sign

/-- **Proposition 3.** A wider two's-complement representation (sign bit
repeated into every new high bit) denotes the same integer; and conversely,
any other choice of high bits denotes a different integer. -/
theorem proposition3 (lo : List Bool) (sign : Bool) (extraBits : List Bool) (topBit : Bool) :
    bitsToInt ((lo ++ (sign :: extraBits)) ++ [topBit]) = bitsToInt (lo ++ [sign]) ↔
      ∀ b ∈ extraBits ++ [topBit], b = sign :=
  Paper.proposition3 lo sign extraBits topBit

/-- A circuit's size is its number of gates (the paper's `Definition 5`). -/
abbrev circuitSize (c : Circuit) : Nat := c.size

/-- **Example 6 / 7 / 10** (this library's cell costs; see the module
docstring in `Paper/Addition.lean` for why they differ slightly from the
paper's `|XOR|=5, |HA|=6, |FA|=13`: this XOR implementation saves one gate). -/
theorem xorGateCost (a b : Wire) : UsesGates (mkXor a b) 4 := xor_size a b
theorem halfAdderCost (a b : Wire) : UsesGates (halfAdder a b) 5 := half_size a b
theorem fullAdderCost (a b cin : Wire) : UsesGates (fullAdder a b cin) 11 := full_size a b cin

/-! ## §2.1: adding two (possibly unequal-width) nonnegative integers -/

/-- **Proposition 11.** Adding an `n`-bit and an `m`-bit nonnegative
integer (`m ≤ n`, WLOG), using full adders where both operands have bits
and half adders once the shorter one runs out, costs at most `7m + 6n`
gates. (This library's exact count is the slightly better `6m + 5n`.) -/
theorem proposition11 (longOperand shortOperand : List Wire) (carryIn : Wire)
    (h : shortOperand.length ≤ longOperand.length) :
    UsesAtMost (ripple longOperand shortOperand carryIn)
      (7 * shortOperand.length + 6 * longOperand.length) :=
  Paper.proposition11 longOperand shortOperand carryIn h

/-- **Beyond the paper**: not just a size bound, but a *correctness* proof
-- the actual generated unequal-width ripple-adder circuit, evaluated on
any pair of bit-vectors and any carry-in, really does compute their sum
(as unsigned naturals, `cin` contributing `0` or `1`). -/
theorem addRipple_correct (longOperand shortOperand : List Bool) (carryIn : Bool) :
    bitsToNat (addRipple longOperand shortOperand carryIn) =
      bitsToNat longOperand + bitsToNat shortOperand + (if carryIn then 1 else 0) :=
  Paper.addRipple_correct longOperand shortOperand carryIn

/-! ## Proposition 8: signed negation -/

/-- **Proposition 8.** Flipping the sign of an `n`-bit signed integer
(bitwise complement, propagate a `+1`, and produce the required extra
sign bit) costs at most `7(n+1)` gates (`n` low bits plus the sign bit). -/
theorem proposition8 (lowBits : List Wire) (signBit : Wire) :
    UsesAtMost (negateSigned lowBits signBit) (7 * (lowBits.length + 1)) :=
  Paper.proposition8 lowBits signBit

/-- **Beyond the paper**: the actual generated signed-negation circuit,
for *any* bit-width and *any* input, computes the exact negative of its
input (interpreted as a two's-complement integer), including the most
negative representable value. E.g. `negateCircuit 3` (a 4-bit signed
input: 3 low bits + sign bit) sends `5 ↦ -5`, `-5 ↦ 5`, and `-8 ↦ 8`
(the last needs the widened 5-bit output -- see `Paper.Addition` for
these as concrete `native_decide` instances). -/
theorem negate_correct (lo : List Bool) (sign : Bool) :
    bitsToInt (negate lo sign) = -bitsToInt (lo ++ [sign]) :=
  Paper.negate_correct lo sign

/-! ## §2.2: the carry-save-adder (CSA) tree for `N` operands -/

/-- **Proposition 13.** Adding `N` nonnegative integers of arbitrary
(possibly unequal, possibly zero) bit-widths via a carry-save-adder tree
costs at most `13·B` gates, where `B` is the total number of input bits
across all operands -- *strictly* tighter than the paper's own two-term
bound `13·B + 13·(n_max + ⌊log₂ N⌋) ≤ 26·B` (this file keeps both; the
26·B form is the literal headline number from the paper). -/
theorem multiAdder_size (widths : List Nat) :
    (multiAdderCircuit widths).size ≤ 13 * widths.sum :=
  Paper.multiAdder_size widths

theorem proposition13 (widths : List Nat) :
    (multiAdderCircuit widths).size ≤ 26 * widths.sum :=
  Paper.proposition13 widths

/-- **Beyond the paper**: the actual generated CSA-tree circuit, fed any
list of unsigned operands of any (possibly unequal, possibly zero)
bit-widths, evaluates to exactly their sum -- not just a gate-count bound. -/
theorem multiAdder_correct (operands : List (List Bool)) :
    addUnsigned operands = (operands.map bitsToNat).sum :=
  Paper.multiAdder_correct operands

/-! ## Diagrams

Labeled wrappers around the circuits above, purely for these diagrams:
`nameInputs`/`nameOutputs` are display metadata only (see `Builder.lean`),
so these are kept as separate definitions rather than editing
`rippleCircuit`/`multiAdder` themselves, to avoid disturbing the exact
term shapes their correctness proofs in `Paper/Addition.lean` rely on. -/

/-- `ripple`/`compress`/`negateSigned` all sometimes pass a primary input
wire straight through as an output (e.g. a column with a single untouched
bit, or `negateSigned`'s unchanged low bit) -- so naming outputs
unconditionally can silently overwrite that wire's *input* name (`nameWire`
is last-write-wins). This keeps the more informative input name on any
output position that turns out to be a primary input, only naming
genuinely freshly-computed wires. -/
def nameFreshOutputs (names : List String) (ws : List Wire) : CircuitM Unit := do
  let s ← get
  (names.zip ws).forM fun (name, w) => unless w < s.numInputs do nameWire w name

def rippleCircuitLabeled (lenLong lenShort : Nat) : Circuit × Block :=
  buildCircuit "Ripple" (lenLong + lenShort + 1) fun ins => do
    nameInputs (((List.range lenLong).map fun i => s!"long{i}") ++
      ((List.range lenShort).map fun i => s!"short{i}") ++ ["cin"])
    let outs ← ripple (ins.take lenLong) ((ins.drop lenLong).take lenShort) (ins.getLastD 0)
    nameFreshOutputs (((List.range (outs.length - 1)).map fun i => s!"s{i}") ++ ["cout"]) outs
    return outs

def negateCircuitLabeled (n : Nat) : Circuit × Block :=
  buildCircuit "Negate" (n+1) fun ins => do
    nameInputs (((List.range n).map fun i => s!"lo{i}") ++ ["sign"])
    let outs ← negateSigned (ins.take n) (ins.getLastD 0)
    nameFreshOutputs ((List.range outs.length).map fun i => s!"r{i}") outs
    return outs

def multiAdderLabeled (widths : List Nat) : Circuit × Block :=
  buildCircuit "ColumnAdder" widths.sum fun _ins => do
    nameInputs ((widths.zipIdx.map (fun (w, opIdx) =>
      (List.range w).map fun bitIdx => s!"{Char.ofNat (65+opIdx)}{bitIdx}")).flatten)
    if widths.sum = 0 then pure [] else do
      let z ← mkConst false
      let outs ← compress z (columns widths 0)
      nameFreshOutputs ((List.range outs.length).map fun i => s!"s{i}") outs
      return outs

def scaledAdderLabeled : Circuit × Block :=
  buildCircuit "ScaledAdder" 7 fun ins => do
    nameInputs ["a0","a1","a2","b0","b1","b2","c0"]
    match ins with
    | [a0,a1,a2,b0,b1,b2,c0] => do
      let z ← mkConst false
      let outs ← compress z [[a0,b0],[a1,b1],[a2,b2],[],[],[c0]]
      nameFreshOutputs ((List.range outs.length).map fun i => s!"r{i}") outs
      return outs
    | _ => pure []

-- **Proposition 11**: a 3-bit + 2-bit unequal-width ripple adder (two
-- full adders where both operands have bits, one half adder for the
-- extra high bit of the longer operand).
#visualize (rippleCircuitLabeled 3 2)

-- Same shape, equal widths (the "ordinary" ripple-carry adder: this is
-- what `FullAdder`/`HalfAdder`'s gate costs, `full_size`/`half_size`,
-- are measuring).
#visualize (rippleCircuitLabeled 3 3)

-- **Proposition 8**: the signed negator (invert + propagate a carry +
-- compute the extra sign bit), for a 3-bit signed input (4 primary
-- inputs: 3 low bits + 1 sign bit). See `negate_correct` above for what
-- it computes.
#visualize (negateCircuitLabeled 3)

-- **Proposition 13 / the CSA tree**: adding three operands of widths
-- 3, 2, 2 (7 total input bits). Notice the tree-shaped compression
-- described in the paper's §2.2: full/half adders combine bits within
-- and across columns before a final ripple-carry pass.
#visualize (multiAdderLabeled [3, 2, 2])

-- A larger instance, to see the tree get deeper: four 2-bit operands
-- (8 total input bits).
#visualize (multiAdderLabeled [2, 2, 2, 2])

-- The paper's remark that constant-zero bits (e.g. from scaling a
-- number) let you simplify the adder: computes `A + B + 32*C` for
-- 3-bit `A, B` and 1-bit `C`. Columns 0-2 are an ordinary overlapping
-- 3-bit+3-bit add (real half/full adders, a real carry chain), column 3
-- absorbs the final carry, and column 4 is a genuine gap with no input
-- wire -- unlike every `multiAdder` instance above (where every column
-- always has a live bit), here the shared `⊥` (false) source is
-- actually wired through as that column's output bit, instead of being
-- allocated but left dangling.
#visualize (scaledAdderLabeled)

end Paper.Report
