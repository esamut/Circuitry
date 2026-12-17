import Circuitry.Generators
import Circuitry.Interp

/-! # Binary Circuits for Multi-Integer Addition: A Primer -- formalization

Companion to the short paper of the same name: gate-count bounds (§1.1,
§1.2, §2.1, §2.2) and, beyond what the paper itself attempts, mechanized
proofs that the actual generated netlists compute the right answer, not
just that they fit a gate budget.

This file is **not** part of the `Circuitry` library target (see
`lakefile.toml`): it's an application of the library to one paper, kept
out of `import Circuitry`'s default closure. `Paper/Report.lean` is a
readable index of every result here, plus `#visualize` diagrams.

Bits and wire lists are **least-significant first** throughout. -/

open Circuitry

namespace Paper

/-! ## §1.1: two's complement identities (Propositions 2 and 3)
All equalities below are in `Int`, not merely congruences modulo the
input width. -/

@[simp] theorem signed_snoc (lo : List Bool) (s : Bool) :
    bitsToInt (lo ++ [s]) = (bitsToNat lo : Int) - (if s then (2:Int)^lo.length else 0) := by
  simp [bitsToInt]

private theorem complement_sum (lo : List Bool) :
    bitsToNat (lo.map (!·)) + bitsToNat lo + 1 = 2 ^ lo.length := by
  induction lo with
  | nil => decide
  | cons b bs ih => cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

/-- **Proposition 2.** Bitwise complement followed by mathematical addition
of one negates any nonempty signed input, including the most negative
representable value. -/
theorem proposition2 (lo : List Bool) (s : Bool) :
    -bitsToInt (lo ++ [s]) = bitsToInt ((lo ++ [s]).map (!·)) + 1 := by
  have h : ((bitsToNat (lo.map (!·)) : Int) + bitsToNat lo + 1) = (2:Int)^lo.length := by
    exact_mod_cast complement_sum lo
  cases s <;> simp <;> omega

/-- Peel off the least significant bit of a nonempty signed word. -/
theorem signed_prepend (b : Bool) (lo : List Bool) (s : Bool) :
    bitsToInt ((b::lo) ++ [s]) = (if b then 1 else 0) + 2 * bitsToInt (lo ++ [s]) := by
  rw [signed_snoc, signed_snoc]; cases b <;> cases s <;> simp [bitsToNat, Int.pow_succ] <;> omega

private theorem signed_append (lo hi : List Bool) (s : Bool) :
    bitsToInt ((lo ++ hi) ++ [s]) = (bitsToNat lo : Int) + 2 ^ lo.length * bitsToInt (hi ++ [s]) := by
  induction lo with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    rw [List.cons_append, signed_prepend, ih]
    cases b <;> simp [bitsToNat, Int.pow_succ, Int.mul_add, Int.mul_assoc,
      Int.mul_comm] <;> omega

private theorem sign_only (hi : List Bool) (s t : Bool) :
    bitsToInt (hi ++ [t]) = (if s then -1 else 0) ↔ (∀ b ∈ hi ++ [t], b = s) := by
  induction hi with
  | nil => cases t <;> cases s <;> decide
  | cons b bs ih =>
    rw [signed_prepend]
    simp only [List.cons_append, List.forall_mem_cons, ← ih]
    cases b <;> cases s <;> simp <;> omega

/-- **Proposition 3.** A wider two's-complement representation (sign bit
repeated into every new high bit) denotes the same integer; and
conversely, any other choice of high bits denotes a different integer.
`extra ++ [t]` is the nonempty extension, so this is exactly the
strict-width case. -/
theorem proposition3 (lo : List Bool) (s : Bool) (extra : List Bool) (t : Bool) :
    bitsToInt ((lo ++ (s :: extra)) ++ [t]) = bitsToInt (lo ++ [s]) ↔
    ∀ b ∈ extra ++ [t], b = s := by
  have eqn := signed_append lo [] s
  simp only [List.append_nil] at eqn
  rw [eqn]
  rw [signed_append, signed_prepend, ← sign_only]
  have hp : (2:Int) ^ lo.length ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide : (0:Int) < 2))
  rw [Int.add_right_inj, Int.mul_eq_mul_left_iff hp, signed_snoc [] s]
  cases s <;> simp [bitsToNat] <;> omega

/-! ## Gate-count bookkeeping -/

/-- Instantiating a component adds exactly `n` gates, regardless of where it is used. -/
def UsesGates (component : CircuitM α) (n : Nat) : Prop :=
  ∀ s, (component.run s).2.gates.size = s.gates.size + n

/-- The same accounting convention, expressed as an upper bound. -/
def UsesAtMost (component : CircuitM α) (n : Nat) : Prop :=
  ∀ s, (component.run s).2.gates.size ≤ s.gates.size + n

private theorem runBind (m : CircuitM α) (f : α → CircuitM β) (s : BuilderState) :
    ((m >>= f).run s) = (f (m.run s).1).run (m.run s).2 := rfl
private theorem runPure (a : α) (s : BuilderState) : (pure a : CircuitM α).run s = (a,s) := rfl

-- Counting rules: a primitive costs one gate; a hierarchical wrapper costs nothing.
private theorem primitive_cost (p : Prim) (ws : List Wire) : UsesGates (newGate p ws) 1 :=
  fun _ => Array.size_push ..
private theorem block_cost (name inputs outputs) (body : CircuitM α) (s : BuilderState) :
    ((withBlock name inputs outputs body).run s).2.gates.size =
      (body.run {s with stack := s.stack.push #[]}).2.gates.size := rfl

private theorem not_cost (a : Wire) : UsesGates (mkNot a) 1 := primitive_cost .not [a]
private theorem and_cost (a b : Wire) : UsesGates (mkAnd a b) 1 := primitive_cost .and [a,b]
private theorem or_cost (a b : Wire) : UsesGates (mkOr a b) 1 := primitive_cost .or [a,b]
private theorem nand_cost (a b : Wire) : UsesGates (mkNand a b) 2 := by
  intro s; simp only [mkNand, block_cost, runBind, not_cost _ _, and_cost _ _ _]

/-- **Example 6 analogue**: OR, NAND, AND. `1 + 2 + 1 = 4` gates (the
paper's own `XOR` circuit costs five; this library's happens to save one). -/
theorem xor_size (a b : Wire) : UsesGates (mkXor a b) 4 := by
  intro s; simp only [mkXor, block_cost, runBind, and_cost _ _ _, nand_cost _ _ _, or_cost _ _ _]

/-- **Example 7 analogue**: one XOR and one AND. `4 + 1 = 5`. -/
theorem half_size (a b : Wire) : UsesGates (halfAdder a b) 5 := by
  intro s; simp only [halfAdder, block_cost, runBind, runPure, and_cost _ _ _, xor_size _ _ _]

/-- **Example 10 analogue**: two half adders and one OR. `5 + 5 + 1 = 11`. -/
theorem full_size (a b cin : Wire) : UsesGates (fullAdder a b cin) 11 := by
  intro s; simp only [fullAdder, block_cost, runBind, runPure, or_cost _ _ _, half_size _ _ _]

/-! ## §2.1: adding two (possibly unequal-width) nonnegative integers -/

/-- Once one operand runs out, use half adders rather than adding padded zeros.
The final carry is exposed as an output. -/
def ripple : List Wire → List Wire → Wire → CircuitM (List Wire)
  | [], [], c => pure [c]
  | a::as, [], c => do
    let (v,k) ← halfAdder a c
    return v :: (← ripple as [] k)
  | [], b::bs, c => do
    let (v,k) ← halfAdder b c
    return v :: (← ripple [] bs k)
  | a::as, b::bs, c => do
    let (v,k) ← fullAdder a b c
    return v :: (← ripple as bs k)

/-- Five gates per input bit, plus one per pair of overlapping bits. -/
theorem ripple_size (as bs : List Wire) (c : Wire) :
    UsesGates (ripple as bs c) (5 * (as.length + bs.length) + min as.length bs.length) := by
  intro s
  induction as, bs, c using ripple.induct generalizing s <;>
    simp_all only [ripple, runBind, runPure, half_size _ _ _, full_size _ _ _ _, List.length_cons, List.length_nil] <;> omega

/-- **Proposition 11.** Paper's `7m + 6n` upper bound (the library's exact
count is `6m + 5n`). -/
theorem proposition11 (long short : List Wire) (carryIn : Wire) (h : short.length ≤ long.length) :
    UsesAtMost (ripple long short carryIn) (7 * short.length + 6 * long.length) := by
  intro s; rw [ripple_size _ _ _ s, Nat.min_eq_right h]; omega

/-! ## Proposition 8: signed negation -/

/-- Invert each input bit and propagate the incoming carry. -/
def complementInc : List Wire → Wire → CircuitM (List Wire × Wire)
  | [], c => pure ([], c)
  | a::as, c => do
    let b ← mkNot a
    let (v,k) ← halfAdder b c
    let (vs,final) ← complementInc as k
    return (v::vs,final)

private theorem complementInc_size (as : List Wire) (c : Wire) (s : BuilderState) :
    ((complementInc as c).run s).2.gates.size = s.gates.size + 6 * as.length := by
  induction as generalizing c s <;>
    simp_all only [complementInc, runBind, runPure, half_size _ _ _, not_cost _ _, List.length_cons, List.length_nil] <;> omega

/-- Negate `lo ++ [sign]` with an extra sign bit. Negation preserves parity,
so the lowest bit needs no gates. The incoming carry at the sign position
is one exactly when every low bit was zero. -/
def negateSigned (lo : List Wire) (sign : Wire) : CircuitM (List Wire) := do
  match lo with
  | [] => return [sign, ← mkConst false]
  | a::as =>
    let c ← mkNot a
    let (ys,k) ← complementInc as c
    let p ← mkNot sign
    let v ← mkXor p k
    let nk ← mkNot k
    let neg ← mkAnd p nk
    return a :: (ys ++ [v,neg])

/-- Standalone, exportable circuit for `negateSigned`: input wires are the
`n` low bits followed by the sign bit (so `n+1` primary inputs total),
output is the negated `n+2`-bit (widened by one, per Proposition 2/8)
two's-complement number. The wiring is pinned to fixed index formulas
(not generic `take`/`getLastD` on the builder's primary-input list),
which is what `buildCircuit` always passes in as `List.range (n+1)`
anyway -- this is what makes `negate_correct` below tractable, the same
reason `rippleCircuit` is written this way. -/
def negateCircuit (n : Nat) : Circuit × Block :=
  buildCircuit "Negate" (n+1) fun _ => negateSigned (List.range n) n

/-- **Proposition 8.** Signed negation, including the extra sign bit,
costs at most seven gates per input bit. -/
theorem proposition8 (lo : List Wire) (sign : Wire) :
    UsesAtMost (negateSigned lo sign) (7 * (lo.length + 1)) := by
  intro s; cases lo with
  | nil => simp only [negateSigned, runBind, runPure, mkConst, primitive_cost _ _ _, List.length_nil]; omega
  | cons a as => simp only [negateSigned, runBind, runPure, and_cost _ _ _, not_cost _ _, xor_size _ _ _,
      complementInc_size, List.length_cons]; omega

/-! ## §2.2: the carry-save-adder (CSA) tree for `N` operands -/

/-- Arrange a row in columns without padding it with zero gates. -/
def insertRow {α} : List α → List (List α) → List (List α)
  | [], cs => cs
  | a::as, [] => [a] :: insertRow as []
  | a::as, c::cs => (a::c) :: insertRow as cs

/-- Number of live bits, counting all columns. -/
def mass {α} (cs : List (List α)) := (cs.map List.length).sum

@[simp] private theorem mass_nil : mass ([] : List (List α)) = 0 := rfl
@[simp] private theorem mass_cons (c : List α) (cs) : mass (c::cs) = c.length + mass cs := rfl

@[simp] theorem mass_insert (row : List α) (cs) : mass (insertRow row cs) = row.length + mass cs := by
  induction row generalizing cs with
  | nil => simp [insertRow]
  | cons a as ih => cases cs <;> simp [insertRow, ih] <;> omega

def carryTo {α} (a : α) : List (List α) → List (List α)
  | [] => [[a]]
  | c::cs => (a::c)::cs

@[simp] private theorem mass_carry (a : α) (cs) : mass (carryTo a cs) = mass cs + 1 := by
  cases cs <;> simp [carryTo] <;> omega

/-- Column compressor with final carry propagation fused in. Three live bits
become a sum here and a carry one column left. With two bits left, emit a
half-adder sum; with one, just expose its wire. Never stop at an empty column.
`z` is a shared false source used only for empty output columns. -/
def compress (z : Wire) : (cs : List (List Wire)) → CircuitM (List Wire)
  | [] => pure []
  | [] :: cs => do return z :: (← compress z cs)
  | [a] :: cs => do return a :: (← compress z cs)
  | [a,b] :: cs => do
    let (v,k) ← halfAdder a b
    return v :: (← compress z (carryTo k cs))
  | (a::b::c::rest) :: cs => do
    let (v,k) ← fullAdder a b c
    compress z ((v::rest) :: carryTo k cs)
termination_by cs => (mass cs, cs.length)
decreasing_by all_goals simp_wf <;> first | decreasing_trivial | (simp_arith <;> omega)

/-- Every cell costs at most eleven gates. Each consumes at least one unit
of live-bit mass (a half adder also retires its sum to the output). -/
private theorem compress_size (z : Wire) (cs : List (List Wire)) (s : BuilderState) :
    ((compress z cs).run s).2.gates.size ≤ s.gates.size + 11 * mass cs := by
  induction cs using compress.induct generalizing s <;> rw [compress] <;>
    simp_all only [runBind, runPure, mass_cons, mass_nil, mass_carry, List.length_cons, List.length_nil] <;>
    first | omega | (apply Nat.le_trans (by apply_assumption); simp only [half_size _ _ _, full_size _ _ _ _] <;> omega) | (apply Nat.le_trans (by apply_assumption); omega)

/-- Assign consecutive primary inputs to the rows of the specified widths. -/
def columns : List Nat → Nat → List (List Wire)
  | [], _ => []
  | w::ws, start => insertRow ((List.range w).map (start + ·)) (columns ws (start+w))

@[simp] theorem columns_mass (ws : List Nat) (start : Nat) : mass (columns ws start) = ws.sum := by
  induction ws generalizing start <;> simp [columns, *]

/-- Concrete, exportable circuit. No input bits means sum zero, encoded by
an empty output vector with no gates. -/
def multiAdder (widths : List Nat) : Circuit × Block :=
  buildCircuit "ColumnAdder" widths.sum fun _ =>
    if widths.sum = 0 then pure [] else do
      let z ← mkConst false
      compress z (columns widths 0)

abbrev multiAdderCircuit (widths : List Nat) : Circuit := (multiAdder widths).1

/-- Worked example of the paper's remark (end of §2.1): "if there are
constant zero bits involved (for example trailing zero bits from scaling
the number) we can drastically simplify the N number adder." Computes
`A + B + 32*C` for 3-bit `A`, `B` and 1-bit `C` (inputs `a0 a1 a2 b0 b1 b2
c0`): columns 0-2 are an *ordinary* overlapping 3-bit+3-bit add (so this
actually contains the half/full adders you'd expect from addition, unlike
a version of this example with no overlap at all), column 3 absorbs the
final carry (so it's a single live bit, not empty), and column 4 is a
genuine gap with *no* input wire at all -- the carry chain provably can't
reach that far, since a single live bit never produces a further carry.
Unlike any `multiAdder`/`columns` instance (where every column always has
a live bit, so the shared `z` source is allocated but unused), here `z`
is wired straight through as column 4's output bit, which is exactly
correct since a column with nothing added to it sums to the constant `0`. -/
def scaledAdder : Circuit × Block :=
  buildCircuit "ScaledAdder" 7 fun ins =>
    match ins with
    | [a0,a1,a2,b0,b1,b2,c0] => do
      let z ← mkConst false
      compress z [[a0,b0],[a1,b1],[a2,b2],[],[],[c0]]
    | _ => pure []

/-- Strengthened Proposition 13. No positive-width or equal-width assumption. -/
theorem multiAdder_size (ws : List Nat) : (multiAdderCircuit ws).size ≤ 13 * ws.sum := by
  unfold multiAdderCircuit
  by_cases h : ws.sum = 0
  · unfold multiAdder; simp only [h, ↓reduceIte]; exact Nat.le_refl 0
  · let s : BuilderState := {numInputs := ws.sum, stack := #[#[], #[]]}
    have hc := compress_size ((mkConst false).run s).1 (columns ws 0) ((mkConst false).run s).2
    simp only [columns_mass] at hc
    have hs : ((mkConst false).run s).2.gates.size = 1 := rfl
    rw [hs] at hc
    unfold multiAdder
    simp only [ite_eq_right h]
    exact Nat.le_trans hc (by omega)

/-- **Proposition 13.** Adding unsigned operands of arbitrary widths costs
at most 26 gates per input bit (literally as stated in the paper; the
strictly tighter `multiAdder_size` above proves `13·B` directly). -/
theorem proposition13 (widths : List Nat) : (multiAdderCircuit widths).size ≤ 26 * widths.sum := by
  have := multiAdder_size widths; omega

/-! ## Semantic proofs: the generated netlists actually compute the right answer

(Beyond the paper, which only reasons about gate counts.) A wire `Bit`
witness records both its value and that it has already been allocated.
Such a witness survives the allocation of subsequent gates. -/

private def step (v : Array Bool) (g : Gate) :=
  v.push (g.prim.eval (g.ins.map (v.getD · false)))
private def vals (x : Array Bool) (s : BuilderState) :=
  s.gates.foldl step (Array.ofFn (n := s.numInputs) (fun i => x.getD i false))
private theorem eval_eq (c : Circuit) (x) : c.evalWires x = vals x {numInputs := c.numInputs, gates := c.gates} := by
  unfold vals; unfold step; simp [Circuit.evalWires]
private theorem vals_size (s : BuilderState) (x) : (vals x s).size = s.numInputs + s.gates.size := by
  have aux (gs : List Gate) (v : Array Bool) : (gs.foldl step v).size = v.size + gs.length := by
    induction gs generalizing v with
    | nil => simp
    | cons g gs ih => simp [ih, step]; omega
  simp [vals, ← Array.foldl_toList, aux]

private def Bit (x : Array Bool) (s : BuilderState) (w : Wire) (b : Bool) := (vals x s)[w]? = some b
private def Ext (x : Array Bool) (s t : BuilderState) := ∀ ⦃w b⦄, Bit x s w b → Bit x t w b
private theorem vals_congr (x : Array Bool) (s t : BuilderState) (hn : s.numInputs = t.numInputs)
    (hg : s.gates = t.gates) : vals x s = vals x t := by unfold vals; rw [hn, hg]

private theorem bit_get (h : Bit x s w b) : (vals x s).getD w false = b := by
  simpa [Array.getD_eq_getD_getElem?, Bit] using congrArg (·.getD false) h

private theorem gate_ok (p : Prim) (ws : List Wire) (s : BuilderState) (x) :
    let r := (newGate p ws).run s
    Ext x s r.2 ∧ Bit x r.2 r.1 (p.eval (ws.map ((vals x s).getD · false))) := by
  change Ext x s {s with gates := s.gates.push ⟨p,ws⟩} ∧ _
  have hv : vals x {s with gates := s.gates.push ⟨p,ws⟩} = step (vals x s) ⟨p,ws⟩ := Array.foldl_push
  constructor
  · intro w b h
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp h
    simp [Bit, hv, step, Array.getElem?_push_lt lt, eq]
  · change (vals x {s with gates := s.gates.push ⟨p,ws⟩})[s.numInputs + s.gates.size]? = _
    rw [hv, ← vals_size s x]; simp [step]

private theorem binary_ok (p : Prim) (a b : Wire) (s : BuilderState) (x) (A B : Bool)
    (ha : Bit x s a A) (hb : Bit x s b B) :
    let r := (newGate p [a,b]).run s
    Ext x s r.2 ∧ Bit x r.2 r.1 (p.eval [A,B]) := by
  simpa only [List.map_cons, List.map_nil, bit_get ha, bit_get hb] using gate_ok p [a,b] s x

private theorem inv_ok (a : Wire) (s : BuilderState) (x) (A : Bool) (ha : Bit x s a A) :
    let r := (mkNot a).run s
    Ext x s r.2 ∧ Bit x r.2 r.1 (!A) := by
  have h := gate_ok .not [a] s x
  obtain ⟨e,v⟩ := h
  refine ⟨e, ?_⟩
  simp only [List.map_cons, List.map_nil, bit_get ha] at v
  cases A <;> exact v

private theorem xor_ok (a b : Wire) (s : BuilderState) (x) (A B : Bool)
    (ha : Bit x s a A) (hb : Bit x s b B) :
    let r := (mkXor a b).run s
    Ext x s r.2 ∧ Bit x r.2 r.1 (A ^^ B) := by
  -- OR, NAND, AND: evaluate this flat four-gate implementation just once.
  let g₁ := (mkOr a b).run s
  let g₂ := (mkAnd a b).run g₁.2
  let g₃ := (mkNot g₂.1).run g₂.2
  let g₄ := (mkAnd g₁.1 g₃.1).run g₃.2
  obtain ⟨e₁,h₁⟩ := binary_ok .or a b s x A B ha hb
  obtain ⟨e₂,h₂⟩ := binary_ok .and a b g₁.2 x A B (e₁ ha) (e₁ hb)
  obtain ⟨e₃,h₃⟩ := inv_ok g₂.1 g₂.2 x _ h₂
  obtain ⟨e₄,h₄⟩ := binary_ok .and g₁.1 g₃.1 g₃.2 x _ _ (e₃ (e₂ h₁)) h₃
  change Ext x s g₄.2 ∧ Bit x g₄.2 g₄.1 _
  exact ⟨fun {_ _} h => e₄ (e₃ (e₂ (e₁ h))), by cases A <;> cases B <;> exact h₄⟩

private theorem half_ok (a b : Wire) (s : BuilderState) (x) (A B : Bool)
    (ha : Bit x s a A) (hb : Bit x s b B) :
    let r := (halfAdder a b).run s
    Ext x s r.2 ∧ Bit x r.2 r.1.1 (A ^^ B) ∧ Bit x r.2 r.1.2 (A && B) := by
  let start := {s with stack := s.stack.push #[]}
  let first := (mkXor a b).run start
  obtain ⟨e,sum⟩ := xor_ok a b start x A B ha hb
  obtain ⟨f,carry⟩ := binary_ok .and a b first.2 x A B (e ha) (e hb)
  have and_eq (a b : Bool) : Prim.and.eval [a,b] = (a && b) := by cases a <;> cases b <;> rfl
  rw [and_eq] at carry
  exact ⟨fun {_ _} t => f (e t), f sum, carry⟩

-- Use the verified interface, not the internals of a half adder, from here on.
attribute [local irreducible] halfAdder

private theorem full_ok (a b c : Wire) (s : BuilderState) (x) (A B C : Bool)
    (ha : Bit x s a A) (hb : Bit x s b B) (hc : Bit x s c C) :
    let r := (fullAdder a b c).run s
    Ext x s r.2 ∧ Bit x r.2 r.1.1 ((A ^^ B) ^^ C) ∧ Bit x r.2 r.1.2 ((A && B) || ((A ^^ B) && C)) := by
  let start := {s with stack := s.stack.push #[]}
  let first := (halfAdder a b).run start
  let next := (halfAdder first.1.1 c).run first.2
  obtain ⟨e,h,k⟩ := half_ok a b start x A B ha hb
  obtain ⟨f,j,l⟩ := half_ok first.1.1 c first.2 x _ C h (e hc)
  obtain ⟨g,v⟩ := binary_ok .or first.1.2 next.1.2 next.2 x _ _ (f k) l
  have eqn (i j : Bool) : Prim.or.eval [i,j] = (i || j) := by cases i <;> cases j <;> rfl
  rw [eqn] at v
  exact ⟨fun {_ _} t => g (f (e t)), g j, v⟩

/-- Pointwise correspondence, also useful for ragged lists of columns. -/
private inductive Paired (R : α → β → Prop) : List α → List β → Prop
  | nil : Paired R [] []
  | cons : R a b → Paired R as bs → Paired R (a::as) (b::bs)

private theorem Paired.lift (f : ∀ {a b}, R a b → S a b) (h : Paired R as bs) : Paired S as bs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (f a) ih

private theorem Paired.carry (v : R a b) (h : Paired (Paired R) as bs) :
    Paired (Paired R) (carryTo a as) (carryTo b bs) := by
  cases h with
  | nil => exact .cons (.cons v .nil) .nil
  | cons c cs => exact .cons (.cons v c) cs

private theorem Paired.append (h1 : Paired R as bs) (h2 : Paired R as' bs') :
    Paired R (as++as') (bs++bs') := by
  induction h1 with
  | nil => exact h2
  | cons r _ ih => exact .cons r ih

private abbrev word (x) (s) := Paired (Bit x s)
private abbrev heap (x) (s) := Paired (word x s)

private def digit (b : Bool) : Nat := if b then 1 else 0
private def weight : List (List Bool) → Nat
  | [] => 0
  | c::cs => (c.map digit).sum + 2 * weight cs

private theorem weight_carry (b : Bool) (cs) : weight (carryTo b cs) = digit b + weight cs := by
  cases cs <;> simp [carryTo, weight] <;> omega

private theorem half_weight (a b : Bool) : digit (a ^^ b) + 2 * digit (a && b) = digit a + digit b := by
  cases a <;> cases b <;> decide
private theorem full_weight (a b c : Bool) :
    digit ((a ^^ b) ^^ c) + 2 * digit ((a && b) || ((a ^^ b) && c)) = digit a + digit b + digit c := by
  cases a <;> cases b <;> cases c <;> decide

attribute [local irreducible] fullAdder

private theorem compress_ok (z : Wire) (cs : List (List Wire)) (s : BuilderState) (x) (bs)
    (hz : Bit x s z false) (hs : heap x s cs bs) :
    let r := (compress z cs).run s
    Ext x s r.2 ∧ ∃ vs, word x r.2 r.1 vs ∧ bitsToNat vs = weight bs := by
  induction cs using compress.induct generalizing s bs with
  | case1 => cases hs; rw [compress]; exact ⟨fun {_ _} h => h, [], .nil, rfl⟩
  | case2 cs ih =>
    rcases hs with _ | ⟨h,tail⟩; cases h
    rename_i tailB
    obtain ⟨e,vs,j,eq⟩ := ih s tailB hz tail
    rw [compress]; exact ⟨e,false::vs,.cons (e hz) j, by simp [bitsToNat,weight,eq]⟩
  | case3 a cs ih =>
    rcases hs with _ | ⟨h,tail⟩; rcases h with _ | ⟨ha,h⟩; cases h
    obtain ⟨e,vs,j,eq⟩ := ih s _ hz tail
    rw [compress]; exact ⟨e,_::vs,.cons (e ha) j, by simp [bitsToNat,weight,eq,digit]⟩
  | case4 a b cs ih =>
    rcases hs with _ | ⟨h,tail⟩; rcases h with _ | ⟨ha,h⟩; rcases h with _ | ⟨hb,h⟩; cases h
    let cell := (halfAdder a b).run s
    obtain ⟨e,v,k⟩ := half_ok a b s x _ _ ha hb
    obtain ⟨f,vs,j,eq⟩ := ih cell.1.2 cell.2 _ (e hz) (Paired.carry k (tail.lift (fun h => h.lift (fun t => e t))))
    rw [compress]; refine ⟨fun {_ _} t => f (e t), _::vs,.cons (f v) j, ?_⟩
    rw [bitsToNat,eq,weight_carry]; simp only [weight,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    rename_i A B
    have balance := half_weight A B; unfold digit at balance ⊢; omega
  | case5 a b c rest cs ih =>
    rcases hs with _ | ⟨h,tail⟩; rcases h with _ | ⟨ha,h⟩; rcases h with _ | ⟨hb,h⟩; rcases h with _ | ⟨hc,hr⟩
    let cell := (fullAdder a b c).run s
    obtain ⟨e,v,k⟩ := full_ok a b c s x _ _ _ ha hb hc
    obtain ⟨f,vs,j,eq⟩ := ih cell.1.1 cell.1.2 cell.2 _ (e hz)
      (.cons (.cons v (hr.lift (fun t => e t))) (Paired.carry k (tail.lift (fun h => h.lift (fun t => e t)))))
    rw [compress]; refine ⟨fun {_ _} t => f (e t), vs,j, ?_⟩
    rw [eq]; simp only [weight, weight_carry,List.map_cons,List.sum_cons]
    rename_i A B C restBits
    have balance := full_weight A B C; omega

private theorem Paired.of_indices (as : List α) (bs : List β) (len : as.length = bs.length)
    (h : ∀ i (hi : i < as.length) (hj : i < bs.length), R as[i] bs[i]) : Paired R as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [Paired.nil]
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      exact .cons (h 0 (by simp) (by simp))
        (ih bs (by simpa using len) (fun i hi hj => h (i+1) (by simpa) (by simpa)))

private theorem Paired.insert (row : Paired R as bs) (cols : Paired (Paired R) cs ds) :
    Paired (Paired R) (insertRow as cs) (insertRow bs ds) := by
  induction row generalizing cs ds with
  | nil => exact cols
  | cons bit _ ih =>
    cases cols with
    | nil => exact .cons (.cons bit .nil) (ih .nil)
    | cons col tail => exact .cons (.cons bit col) (ih tail)

private theorem weight_insert (row : List Bool) (cs) :
    weight (insertRow row cs) = bitsToNat row + weight cs := by
  induction row generalizing cs with
  | nil => simp [insertRow,bitsToNat]
  | cons b bs ih => cases cs <;> simp [insertRow,weight,bitsToNat,digit,ih] <;> omega

private def arrange (rows : List (List Bool)) := rows.foldr insertRow []
private theorem sum_rows (rows : List (List Bool)) : weight (arrange rows) = (rows.map bitsToNat).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih => exact (weight_insert row (arrange rows)).trans (by rw [ih]; rfl)

private theorem columns_ok (rows : List (List Bool)) (start : Nat)
    (h : ∀ i (hi : i < rows.flatten.length), Bit x s (start+i) rows.flatten[i]) :
    heap x s (columns (rows.map List.length) start) (arrange rows) := by
  induction rows generalizing start with
  | nil => exact .nil
  | cons row rows ih =>
    apply Paired.insert
    · apply Paired.of_indices _ _ (by simp)
      intro i _ hi
      have atBit := h i (by simp only [List.flatten_cons,List.length_append]; omega)
      simpa only [List.flatten_cons,List.getElem_append_left hi,List.getElem_map,List.getElem_range] using atBit
    · apply ih; intro i hi
      have atBit := h (row.length+i) (by simp only [List.flatten_cons,List.length_append]; omega)
      simpa [List.flatten_cons,List.getElem_append_right, Nat.add_assoc] using atBit

private theorem inputCount_unchanged (z : Wire) (cs : List (List Wire)) (s : BuilderState) :
    ((compress z cs).run s).2.numInputs = s.numInputs := by
  have bindRule {α β : Type} (m : CircuitM α) (f : α → CircuitM β) (s : BuilderState) :
      ((m >>= f).run s) = (f (m.run s).1).run (m.run s).2 := rfl
  have pureRule {α : Type} (a : α) (s : BuilderState) : (pure a : CircuitM α).run s = (a,s) := rfl
  have halfRule (a b : Wire) (s : BuilderState) : ((halfAdder a b).run s).2.numInputs = s.numInputs := by
    unfold halfAdder; rfl
  have fullRule (a b c : Wire) (s : BuilderState) : ((fullAdder a b c).run s).2.numInputs = s.numInputs := by
    unfold fullAdder halfAdder; rfl
  induction cs using compress.induct generalizing s <;> rw [compress] <;>
    simp_all only

private theorem word_reads (h : word x s ws vs) : ws.map ((vals x s).getD · false) = vs := by
  induction h with
  | nil => rfl
  | cons bit _ ih => simp only [List.map_cons, bit_get bit, ih]

/-- Feed each operand's bits to consecutive inputs, then read the unsigned output.
Both operands and results use least-significant-bit-first order. -/
def addUnsigned (operands : List (List Bool)) : Nat :=
  let circuit := multiAdderCircuit (operands.map List.length)
  bitsToNat (circuit.eval operands.flatten.toArray).toList

/-- For *every* list of unsigned binary operands (not just a test width),
the actual generated circuit evaluates to their mathematical sum. -/
theorem multiAdder_correct (operands : List (List Bool)) :
    addUnsigned operands = (operands.map bitsToNat).sum := by
  let widths := operands.map List.length
  let input := operands.flatten.toArray
  let start : BuilderState := {numInputs := widths.sum, stack := #[#[], #[]]}
  let zeroGate := (mkConst false).run start
  have primary : ∀ i (hi : i < operands.flatten.length), Bit input start (0+i) operands.flatten[i] := by
    intro i hi
    have bound : i < widths.sum := by simpa [widths] using hi
    simp [Bit,vals,start,input,bound]; rw [getElem?_pos operands.flatten i hi]; rfl
  have cols := columns_ok operands 0 primary
  by_cases noBits : widths.sum = 0
  · have empty : operands.flatten = [] := List.length_eq_zero_iff.mp (by simpa [widths] using noBits)
    have total : ∀ row ∈ operands, bitsToNat row = 0 := by
      intro row mem
      have : row = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb => by
        have : b ∈ operands.flatten := List.mem_flatten.mpr ⟨row,mem,hb⟩
        simp [empty] at this
      simp [this,bitsToNat]
    change bitsToNat (((multiAdder widths).1.eval input).toList) = _
    unfold multiAdder; simp only [ite_eq_left noBits]
    rw [Circuit.eval]; change bitsToNat (Array.map _ (#[] : Array Wire)).toList = _
    simp only [Array.map_empty, Array.toList_empty, bitsToNat]
    symm; exact List.sum_eq_zero_iff_forall_eq_nat.mpr (by simpa using total)
  · obtain ⟨preserve,low⟩ := gate_ok (.const false) [] start input
    let done := (compress zeroGate.1 (columns widths 0)).run zeroGate.2
    obtain ⟨_,vs,output,value⟩ := compress_ok zeroGate.1 (columns widths 0) zeroGate.2 input
      (arrange operands) low (cols.lift (fun row => row.lift (fun bit => preserve bit)))
    have count : done.2.numInputs = widths.sum := inputCount_unchanged ..
    have reads := word_reads output
    change done.1.map ((vals input done.2).getD · false) = vs at reads
    change bitsToNat (((multiAdder widths).1.eval input).toList) = _
    unfold multiAdder; simp only [ite_eq_right noBits]
    change bitsToNat (({numInputs := widths.sum, gates := done.2.gates, outputs := done.1.toArray} : Circuit).eval input).toList = _
    rw [Circuit.eval,eval_eq]; simp only [Array.toList_map]
    rw [← count]; change bitsToNat (done.1.map ((vals input done.2).getD · false)) = _
    rw [reads,value,sum_rows]

/-! ### Verifying the unequal-width ripple adder -/

private theorem half_inputs (a b : Wire) (s : BuilderState) :
    ((halfAdder a b).run s).2.numInputs = s.numInputs := by unfold halfAdder; rfl
private theorem full_inputs (a b c : Wire) (s : BuilderState) :
    ((fullAdder a b c).run s).2.numInputs = s.numInputs := by unfold fullAdder halfAdder; rfl

private theorem ripple_ok (as bs : List Wire) (c : Wire) (s : BuilderState) (x)
    (left right : List Bool) (carry : Bool) (ha : word x s as left) (hb : word x s bs right)
    (hc : Bit x s c carry) :
    let r := (ripple as bs c).run s
    Ext x s r.2 ∧ r.2.numInputs = s.numInputs ∧ ∃ vs, word x r.2 r.1 vs ∧
      bitsToNat vs = bitsToNat left + bitsToNat right + digit carry := by
  induction as,bs,c using ripple.induct generalizing s left right carry with
  | case1 c => rw [ripple]; cases ha; cases hb; exact ⟨fun {_ _} h => h,rfl,[carry],.cons hc .nil,by simp [bitsToNat,digit]⟩
  | case2 a as c ih =>
    rw [ripple]; rcases ha with _ | ⟨head,tail⟩; cases hb; rename_i A As
    let cell := (halfAdder a c).run s
    obtain ⟨e,sum,k⟩ := half_ok a c s x A carry head hc
    obtain ⟨f,n,vs,j,eq⟩ := ih cell.1.2 cell.2 As [] _ (tail.lift (fun h => e h)) .nil k
    refine ⟨fun {_ _} h => f (e h), n.trans (half_inputs ..), _::vs,.cons (f sum) j,?_⟩
    have balance := half_weight A carry; simp [bitsToNat, eq, digit] at balance ⊢; omega
  | case3 b bs c ih =>
    rw [ripple]; cases ha; rcases hb with _ | ⟨head,tail⟩; rename_i B Bs
    let cell := (halfAdder b c).run s
    obtain ⟨e,sum,k⟩ := half_ok b c s x B carry head hc
    obtain ⟨f,n,vs,j,eq⟩ := ih cell.1.2 cell.2 [] Bs _ .nil (tail.lift (fun h => e h)) k
    refine ⟨fun {_ _} h => f (e h), n.trans (half_inputs ..), _::vs,.cons (f sum) j,?_⟩
    have balance := half_weight B carry; simp [bitsToNat, eq, digit] at balance ⊢; omega
  | case4 a as b bs c ih =>
    rw [ripple]; rcases ha with _ | ⟨headA,tailA⟩; rcases hb with _ | ⟨headB,tailB⟩; rename_i A As B Bs
    let cell := (fullAdder a b c).run s
    obtain ⟨e,sum,k⟩ := full_ok a b c s x A B carry headA headB hc
    obtain ⟨f,n,vs,j,eq⟩ := ih cell.1.2 cell.2 As Bs _ (tailA.lift (fun h => e h)) (tailB.lift (fun h => e h)) k
    refine ⟨fun {_ _} h => f (e h), n.trans (full_inputs ..), _::vs,.cons (f sum) j,?_⟩
    have balance := full_weight A B carry; simp [bitsToNat, eq, digit] at balance ⊢; omega

/-- Build a standalone circuit for `ripple`, with input order `long ++ short ++ [cin]`.
The wiring is pinned to fixed index formulas (not generic `take`/`drop` on
the builder's primary-input list), which is what `buildCircuit` always
passes in as `List.range numInputs` anyway. -/
def rippleCircuit (lenLong lenShort : Nat) : Circuit × Block :=
  buildCircuit "Ripple" (lenLong + lenShort + 1) fun _ =>
    ripple (List.range lenLong) ((List.range lenShort).map (lenLong + ·)) (lenLong + lenShort)

/-- Evaluate the generated (possibly unequal-width) ripple adder on explicit
bits, carrying in `cin`. The result is `max long short + 1` bits, LSB first. -/
def addRipple (long short : List Bool) (cin : Bool) : List Bool :=
  (((rippleCircuit long.length short.length).1.eval (long ++ short ++ [cin]).toArray)).toList

/-- **Mechanized Proposition 11, for actual evaluation, not just a cost
bound**: the generated ripple-adder circuit, for *any* pair of bit-widths
(not just equal ones), computes the sum of the two unsigned operands and
the carry-in, for every input. -/
theorem addRipple_correct (long short : List Bool) (cin : Bool) :
    bitsToNat (addRipple long short cin) =
      bitsToNat long + bitsToNat short + (if cin then 1 else 0) := by
  let input := (long ++ short ++ [cin]).toArray
  -- `s` matches `buildCircuit`'s own initial state exactly (default stack
  -- `#[#[]]`); `s1` is `s` after `withBlock`'s internal push, which is what
  -- `ripple` actually runs against.
  let s : BuilderState := {numInputs := long.length + short.length + 1}
  let s1 : BuilderState := {s with stack := s.stack.push #[]}
  have novals : vals input s = Array.ofFn (n := s.numInputs) (fun i => input.getD i false) := rfl
  have primary : ∀ w (hw : w < input.size), Bit input s w (input.getD w false) := by
    intro w hw
    have hw' : w < s.numInputs := by
      simp only [input, List.size_toArray, List.length_append, List.length_cons, List.length_nil] at hw
      simp only [s]; omega
    simp only [Bit, novals, Array.getElem?_ofFn, hw', dite_eq_left]
  have getD_eq (i : Nat) : input.getD i false = (long ++ (short ++ [cin]))[i]?.getD false := by
    show (long ++ short ++ [cin]).toArray.getD i false = _
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.append_assoc]
  have getD_left (l r : List Bool) (i : Nat) (hi : i < l.length) :
      (l ++ r)[i]?.getD false = l[i] := by
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  have getD_right (l r : List Bool) (i : Nat) (hi : l.length ≤ i) :
      (l ++ r)[i]?.getD false = r[i-l.length]?.getD false := by
    rw [List.getElem?_append_right hi]
  have longBits : word input s (List.range long.length) long := by
    apply Paired.of_indices _ _ (by simp)
    intro i hi hj
    have h := primary i (by simp [input]; omega)
    have eq1 : input.getD i false = long[i] := by
      rw [getD_eq, getD_left _ (short ++ [cin]) i hj]
    rw [List.getElem_range] at *
    rwa [eq1] at h
  have shortBits : word input s ((List.range short.length).map (long.length + ·)) short := by
    apply Paired.of_indices _ _ (by simp)
    intro i hi hj
    have h := primary (long.length+i) (by simp [input]; omega)
    have eq1 : input.getD (long.length+i) false = short[i] := by
      rw [getD_eq, getD_right long (short ++ [cin]) (long.length+i) (by omega),
        show long.length+i-long.length = i by omega, getD_left short [cin] i hj]
    simp only [List.getElem_map, List.getElem_range]
    rwa [eq1] at h
  have cinBit : Bit input s (long.length + short.length) cin := by
    have h := primary (long.length+short.length) (by simp [input])
    have eq1 : input.getD (long.length+short.length) false = cin := by
      rw [getD_eq, getD_right long (short ++ [cin]) (long.length+short.length) (by omega),
        show long.length+short.length-long.length = short.length by omega,
        getD_right short [cin] short.length (Nat.le_refl _), show short.length-short.length = 0 by omega]
      rfl
    rwa [eq1] at h
  let done := (ripple (List.range long.length) ((List.range short.length).map (long.length+·))
    (long.length+short.length)).run s1
  obtain ⟨_,numEq,vs,wordVal,value⟩ := ripple_ok (List.range long.length) ((List.range short.length).map (long.length + ·))
    (long.length+short.length) s1 input long short cin longBits shortBits cinBit
  change bitsToNat (((rippleCircuit long.length short.length).1.eval input)).toList = _
  have numInputsEq : long.length+short.length+1 = done.2.numInputs := by
    rw [show long.length+short.length+1 = s1.numInputs from rfl, ← numEq]
  change bitsToNat (({numInputs := long.length+short.length+1, gates := done.2.gates, outputs := done.1.toArray} :
    Circuit).eval input).toList = _
  rw [Circuit.eval, eval_eq]; simp only [Array.toList_map]
  rw [vals_congr input {numInputs := long.length+short.length+1, gates := done.2.gates} done.2 numInputsEq rfl]
  change bitsToNat (done.1.map ((vals input done.2).getD · false)) = _
  rw [word_reads wordVal]
  simp only [digit] at value; omega

/-! ### Verifying the signed negator -/

-- The two high output bits produced by the signed negator. In particular,
-- the sign of the widened result is *not* an unsigned carry-out bit.
private def high (sign k : Bool) := [(!sign ^^ k), (!sign && !k)]
private theorem high_balance (sign k : Bool) :
    bitsToInt (high sign k) + bitsToInt [sign] = (if k then 0 else -1) := by
  cases sign <;> cases k <;> decide

private theorem complement_ok (as : List Wire) (c : Wire) (s : BuilderState) (x) (bs carry)
    (ha : word x s as bs) (hc : Bit x s c carry) :
    let r := (complementInc as c).run s
    Ext x s r.2 ∧ r.2.numInputs = s.numInputs ∧ ∃ ys k, word x r.2 r.1.1 ys ∧ Bit x r.2 r.1.2 k ∧
      ∀ sign, bitsToInt (ys ++ high sign k) + bitsToInt (bs ++ [sign]) = (if carry then 0 else -1) := by
  induction as generalizing s bs c carry with
  | nil => cases ha; exact ⟨fun {_ _} h => h,rfl,[],carry,.nil,hc,fun sign => high_balance sign carry⟩
  | cons a as ih =>
    rcases ha with _ | ⟨head,tail⟩; rename_i A As
    let inv := (mkNot a).run s
    let cell := (halfAdder inv.1 c).run inv.2
    obtain ⟨e,neg⟩ := inv_ok a s x A head
    obtain ⟨f,sum,k⟩ := half_ok inv.1 c inv.2 x (!A) carry neg (e hc)
    -- Recurse in the extended builder state, where the remaining inputs
    -- still have their original values.
    obtain ⟨g,n,ys,K,j,final,eq⟩ := ih cell.1.2 cell.2 As _ (tail.lift (fun bit => f (e bit))) k
    refine ⟨fun {_ _} t => g (f (e t)), n.trans (half_inputs inv.1 c inv.2), _::ys,K,.cons (g sum) j,final,?_⟩
    intro sign
    have rest := eq sign
    have peel (b : Bool) (ys : List Bool) : bitsToInt ((b::ys) ++ high sign K) =
        (if b then 1 else 0) + 2 * bitsToInt (ys ++ high sign K) := by
      simpa [high,List.append_assoc] using signed_prepend b (ys ++ [!sign ^^ K]) (!sign && !K)
    rw [peel,signed_prepend]
    cases A <;> cases carry <;> simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at rest ⊢ <;> omega

private theorem negateSigned_ok (lo : List Wire) (sign : Wire) (s : BuilderState) (x) (bs : List Bool) (SGN : Bool)
    (hlo : word x s lo bs) (hsign : Bit x s sign SGN) :
    let r := (negateSigned lo sign).run s
    Ext x s r.2 ∧ r.2.numInputs = s.numInputs ∧
      ∃ vs, word x r.2 r.1 vs ∧ bitsToInt vs = -bitsToInt (bs ++ [SGN]) := by
  cases lo with
  | nil =>
    cases hlo; rw [negateSigned]
    obtain ⟨e, zero⟩ := gate_ok (.const false) [] s x
    refine ⟨e, rfl, [SGN, false], .cons (e hsign) (.cons zero .nil), ?_⟩
    cases SGN <;> decide
  | cons a as =>
    rcases hlo with _ | ⟨ha, tail⟩; rename_i A As
    rw [negateSigned]
    let inv := (mkNot a).run s
    let afterC := (complementInc as inv.1).run inv.2
    let afterP := (mkNot sign).run afterC.2
    let afterV := (mkXor afterP.1 afterC.1.2).run afterP.2
    let afterNK := (mkNot afterC.1.2).run afterV.2
    let afterNeg := (mkAnd afterP.1 afterNK.1).run afterNK.2
    obtain ⟨e1, hC⟩ := inv_ok a s x A ha
    obtain ⟨e2, n2, ys, K, wordYs, bitK, balance⟩ :=
      complement_ok as inv.1 inv.2 x As (!A) (tail.lift (fun h => e1 h)) hC
    obtain ⟨e3, hP⟩ := inv_ok sign afterC.2 x SGN (e2 (e1 hsign))
    obtain ⟨e4, hV⟩ := xor_ok afterP.1 afterC.1.2 afterP.2 x (!SGN) K hP (e3 bitK)
    obtain ⟨e5, hNK⟩ := inv_ok afterC.1.2 afterV.2 x K (e4 (e3 bitK))
    obtain ⟨e6, hNegRaw⟩ := binary_ok .and afterP.1 afterNK.1 afterNK.2 x (!SGN) (!K) (e5 (e4 hP)) hNK
    have and_eq (a b : Bool) : Prim.and.eval [a,b] = (a && b) := by cases a <;> cases b <;> rfl
    rw [and_eq] at hNegRaw
    refine ⟨fun {_ _} t => e6 (e5 (e4 (e3 (e2 (e1 t))))), n2.trans rfl,
      A :: ys ++ [(!SGN ^^ K), (!SGN && !K)],
      .cons (e6 (e5 (e4 (e3 (e2 (e1 ha))))))
        (Paired.append (wordYs.lift (fun bit => e6 (e5 (e4 (e3 bit)))))
          (.cons (e6 (e5 hV)) (.cons hNegRaw .nil))), ?_⟩
    have rest := balance SGN
    have peel (b : Bool) (ys : List Bool) : bitsToInt ((b::ys) ++ high SGN K) =
        (if b then 1 else 0) + 2 * bitsToInt (ys ++ high SGN K) := by
      simpa [high,List.append_assoc] using signed_prepend b (ys ++ [!SGN ^^ K]) (!SGN && !K)
    show bitsToInt ((A::ys) ++ high SGN K) = _
    rw [peel, signed_prepend A As SGN]
    cases A <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at rest ⊢ <;> omega

/-- Evaluate the generated signed-negation circuit on an explicit
`(n+1)`-bit two's-complement number `lo ++ [sign]` (LSB first). The
result is `n+2` bits (widened by one, as required by Proposition 2/8). -/
def negate (lo : List Bool) (sign : Bool) : List Bool :=
  ((negateCircuit lo.length).1.eval (lo ++ [sign]).toArray).toList

/-- **Mechanized Proposition 2, for actual evaluation**: the generated
signed-negation circuit, for *any* bit-width and *any* input, computes the
exact negative of its input (interpreted as a two's-complement integer),
including the most negative representable value (which needs the extra
output bit to represent -- see `negate_most_negative` below). -/
theorem negate_correct (lo : List Bool) (sign : Bool) :
    bitsToInt (negate lo sign) = -bitsToInt (lo ++ [sign]) := by
  let input := (lo ++ [sign]).toArray
  -- `s` matches `buildCircuit`'s own initial state exactly (default stack
  -- `#[#[]]`); `s1` is `s` after `withBlock`'s internal push, which is
  -- what `negateSigned` actually runs against.
  let s : BuilderState := {numInputs := lo.length + 1}
  let s1 : BuilderState := {s with stack := s.stack.push #[]}
  have novals : vals input s = Array.ofFn (n := s.numInputs) (fun i => input.getD i false) := rfl
  have primary : ∀ w (hw : w < input.size), Bit input s w (input.getD w false) := by
    intro w hw
    have hw' : w < s.numInputs := by
      simp only [input, List.size_toArray, List.length_append, List.length_cons, List.length_nil] at hw
      simp only [s]; omega
    simp only [Bit, novals, Array.getElem?_ofFn, hw', dite_eq_left]
  have getD_eq (i : Nat) : input.getD i false = (lo ++ [sign])[i]?.getD false := by
    show (lo ++ [sign]).toArray.getD i false = _
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have getD_left (i : Nat) (hi : i < lo.length) : (lo ++ [sign])[i]?.getD false = lo[i] := by
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  have loBits : word input s (List.range lo.length) lo := by
    apply Paired.of_indices _ _ (by simp)
    intro i hi hj
    have h := primary i (by simp [input]; omega)
    rw [List.getElem_range] at *
    rwa [getD_eq, getD_left i hj] at h
  have signBit : Bit input s lo.length sign := by
    have h := primary lo.length (by simp [input])
    have eq1 : input.getD lo.length false = sign := by
      rw [getD_eq, List.getElem?_append_right (Nat.le_refl _)]; simp
    rwa [eq1] at h
  let done := (negateSigned (List.range lo.length) lo.length).run s1
  obtain ⟨_,numEq,vs,wordVal,value⟩ := negateSigned_ok (List.range lo.length) lo.length s1 input lo sign loBits signBit
  change bitsToInt (((negateCircuit lo.length).1.eval input)).toList = _
  have numInputsEq : lo.length+1 = done.2.numInputs := by
    rw [show lo.length+1 = s1.numInputs from rfl, ← numEq]
  change bitsToInt (({numInputs := lo.length+1, gates := done.2.gates, outputs := done.1.toArray} :
    Circuit).eval input).toList = _
  rw [Circuit.eval, eval_eq]; simp only [Array.toList_map]
  rw [vals_congr input {numInputs := lo.length+1, gates := done.2.gates} done.2 numInputsEq rfl]
  change bitsToInt (done.1.map ((vals input done.2).getD · false)) = _
  rw [word_reads wordVal, value]

/-! ### Concrete sanity checks, mirroring `Circuitry.Correctness`'s style -/

/-- `negateCircuit 3` negates a 3-low-bit signed number (4 bits total,
range `[-8,7]`): concretely, the actual generated circuit computes `-5`
from `5`. -/
example : bitsToInt (negate (natToBits 3 5) false) = -5 := by native_decide

/-- And `+5` from `-5`. -/
example : bitsToInt (negate (natToBits 3 (-5 % 16).toNat) true) = 5 := by native_decide

/-- The most negative 4-bit number, `-8`, needs the widened (5-bit)
output to represent its negation `+8` (Quirk 1 / Proposition 2's point:
`-k` for the most negative `k` doesn't fit back in the original width). -/
example : bitsToInt (negate [false,false,false] true) = 8 := by native_decide

/-- Fully mechanized, for *every* 4-bit signed input (not just the three
instances above): the generated circuit negates correctly, by brute-force
evaluation of the actual netlist over all `16` inputs. -/
example : ∀ i < 8, ∀ sign : Bool,
    bitsToInt (negate (natToBits 3 i) sign) = -bitsToInt ((natToBits 3 i) ++ [sign]) := by
  intro i hi sign; exact negate_correct (natToBits 3 i) sign

end Paper
