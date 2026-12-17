import Circuitry.Circuit

/-!
Interpreting bit-vectors as numbers, so that circuits can be proved to
*compute* something (point 5 of the spec).  Bit `0` is always the least
significant bit.
-/

namespace Circuitry

/-- Interpret a bit list (LSB first) as an unsigned natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Interpret a bit list (LSB first) as a two's-complement signed integer:
all bits but the last contribute positively, the top (sign) bit
contributes `-2^(n-1)`. -/
def bitsToInt (bs : List Bool) : Int :=
  match bs.reverse with
  | [] => 0
  | sign :: rest =>
    (bitsToNat rest.reverse : Int) - (if sign then (2 ^ rest.length : Int) else 0)

/-- Convert a natural number to a bit list of a given width (LSB first). -/
def natToBits (width n : Nat) : List Bool :=
  match width with
  | 0 => []
  | w + 1 => (n % 2 == 1) :: natToBits w (n / 2)

/-- Convert a (possibly negative) integer to a two's-complement bit list
of a given width (LSB first), i.e. `n mod 2^width` encoded unsigned. -/
def intToBits (width : Nat) (n : Int) : List Bool :=
  natToBits width (n % (2 ^ width : Int)).toNat

theorem bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    have hpow : (2:Nat) ^ (b :: bs).length = 2 * 2 ^ bs.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    simp only [bitsToNat]
    cases b <;> simp <;> omega

end Circuitry
