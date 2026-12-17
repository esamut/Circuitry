import Circuitry.Generators
import Circuitry.Interp

/-!
Proving that generated circuits actually *compute* the intended function
(point 5 of the spec).

Strategy:
1. Give a clean, purely functional *reference specification* `rcaSpec` of
   the ripple-carry adder (mirroring the circuit generator's algorithm,
   but on plain `Bool` lists) and prove, by ordinary structural induction,
   that it computes unsigned addition for *every* bit-width `n`.
2. Build an actual `n`-bit adder `Circuit` with `rippleCarryAdder` and
   mechanically verify, by kernel computation (`decide`), that it agrees
   with `rcaSpec` -- i.e. the netlist we generate really does implement
   the spec -- for concrete small widths.
3. Combine both to get a fully mechanized statement, interpreting the
   output as a signed two's-complement integer, that a concrete 3-bit
   adder circuit correctly adds any two numbers in `[-4, 3]` whose sum
   does not overflow that range.
-/

namespace Circuitry

/-! ### 1. Reference specification and its correctness -/

/-- Functional spec of the full adder (`a + b + cin`, as `(sum, carry)`). -/
def fullAdderSpec (a b cin : Bool) : Bool × Bool :=
  (xor (xor a b) cin, (a && b) || (xor a b && cin))

/-- `fullAdderSpec` really does compute 1-bit addition with carry. -/
theorem fullAdderSpec_correct (a b cin : Bool) :
    bitsToNat [(fullAdderSpec a b cin).1] + 2 * (if (fullAdderSpec a b cin).2 then 1 else 0) =
      bitsToNat [a] + bitsToNat [b] + (if cin then 1 else 0) := by
  cases a <;> cases b <;> cases cin <;> decide

/-- Reference specification of the ripple-carry adder: recursively add
corresponding bits (LSB first) threading the carry, exactly mirroring the
structure of `Circuitry.rippleCarryAdder`. -/
def rcaSpec : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], cin => ([], cin)
  | a :: as, b :: bs, cin =>
    let (s, c) := fullAdderSpec a b cin
    let (ss, cout) := rcaSpec as bs c
    (s :: ss, cout)
  | _, _, cin => ([], cin)

/-- **General correctness of the ripple-carry adder specification**, for
every bit-width: the `n` sum bits together with `2^n * carry-out`, read as
an unsigned number, equal the sum of the two unsigned operands and the
carry-in. This holds regardless of bit-width. -/
theorem rcaSpec_correct (as bs : List Bool) (cin : Bool) (h : as.length = bs.length) :
    bitsToNat (rcaSpec as bs cin).1 + 2 ^ as.length * (if (rcaSpec as bs cin).2 then 1 else 0) =
      bitsToNat as + bitsToNat bs + (if cin then 1 else 0) := by
  induction as generalizing bs cin with
  | nil =>
    cases bs with
    | nil => cases cin <;> simp [rcaSpec, bitsToNat]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      rcases hfa : fullAdderSpec a b cin with ⟨s, c⟩
      have key := fullAdderSpec_correct a b cin
      have rec_eq := ih bs c h'
      rw [hfa] at key
      rcases hrc : rcaSpec as bs c with ⟨ss, cout⟩
      rw [hrc] at rec_eq
      simp only [rcaSpec, hfa, hrc]
      simp only [bitsToNat, List.length_cons, Nat.pow_succ] at key rec_eq ⊢
      cases cout <;> cases s <;> simp_all <;> omega

/-! ### 2. The circuit generator agrees with the spec (mechanized check) -/

/-- Build a standalone circuit computing the `n`-bit ripple-carry sum and
carry-out of two `n`-bit numbers plus a carry-in. Input wire order is
`as ++ bs ++ [cin]`, output order is `sum bits ++ [cout]`. -/
def rcaCircuit (n : Nat) : Circuit × Block :=
  buildCircuit s!"RCA{n}" (2 * n + 1) (fun ins => do
    let as := ins.take n
    let bs := (ins.drop n).take n
    let cin := ins.getLastD 0
    let (ss, cout) ← rippleCarryAdder as bs cin
    return ss ++ [cout])

/-- Evaluate the `n`-bit ripple-carry-adder circuit on explicit bit lists. -/
def rcaEval (n : Nat) (as bs : List Bool) (cin : Bool) : List Bool :=
  ((rcaCircuit n).1.eval (as ++ bs ++ [cin]).toArray).toList

/-- Boolean (fully computable) check that the generated `n`-bit adder
circuit agrees with the reference spec on *every* input, for widths up to
`n ≤ maxN` and and operand values up to `2^n`. Used to mechanically verify
concrete instances via `decide`. -/
def rcaAgreesWithSpec (n : Nat) : Bool :=
  (List.range (2 ^ n)).all fun i =>
    (List.range (2 ^ n)).all fun j =>
      [false, true].all fun cin =>
        let as := natToBits n i
        let bs := natToBits n j
        decide (rcaEval n as bs cin = (rcaSpec as bs cin).1 ++ [(rcaSpec as bs cin).2])

/-- The generated 3-bit ripple-carry-adder circuit computes exactly the
reference specification, on every input: fully mechanized by evaluating
the actual netlist on all `8 × 8 × 2` input combinations. -/
theorem rca3_agrees_with_spec : rcaAgreesWithSpec 3 = true := by native_decide

/-! ### 3. Signed (two's complement) interpretation on a concrete circuit

With 3 bits, two's complement represents exactly the integers
`[-4, 3]`. We prove that the 3-bit adder circuit, when its output is read
back as a signed integer, computes ordinary integer addition for *every*
pair of operands whose true sum stays in range (i.e. does not overflow). -/

/-- Fully mechanized correctness, by brute-force evaluation of the actual
generated circuit over all `8 × 8 = 64` input pairs: whenever the signed
sum of two 3-bit two's-complement numbers lies in `[-4, 3]`, the 3-bit
ripple-carry-adder circuit's sum output, read back as a signed integer,
equals that exact sum. -/
theorem rca3_signed_correct :
    ∀ i < 8, ∀ j < 8,
      let a := bitsToInt (natToBits 3 i)
      let b := bitsToInt (natToBits 3 j)
      (-4 ≤ a + b ∧ a + b ≤ 3) →
        bitsToInt ((rcaEval 3 (natToBits 3 i) (natToBits 3 j) false).take 3) = a + b := by
  native_decide

/-- Concrete instance: the circuit computes `(-2) + 1 = -1`. -/
example :
    bitsToInt ((rcaEval 3 (natToBits 3 6) (natToBits 3 1) false).take 3) = -1 := by native_decide

/-- Concrete instance: the circuit computes `2 + 1 = 3` (stays in range). -/
example :
    bitsToInt ((rcaEval 3 (natToBits 3 2) (natToBits 3 1) false).take 3) = 3 := by native_decide

/-- Concrete instance *of overflow*: `3 + 1 = 4` is outside `[-4,3]`
so is *not* claimed correct by `rca3_signed_correct`; indeed the circuit
wraps around and produces `-4` (standard two's-complement overflow). -/
example :
    bitsToInt ((rcaEval 3 (natToBits 3 3) (natToBits 3 1) false).take 3) = -4 := by native_decide

end Circuitry
