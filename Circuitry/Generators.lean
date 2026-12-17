import Circuitry.Derived

/-!
**Circuit generating functions**: ordinary Lean functions (recursive /
using `List` combinators) that build circuits of arbitrary size, e.g. an
`n`-bit ripple-carry adder for any `n`. Each call site is wrapped in
`withBlock` so the resulting hierarchy (adder → full adders → gates) can be
explored in the visualizer.
-/

namespace Circuitry

/-- Half adder: `sum = a XOR b`, `carry = a AND b`. -/
def halfAdder (a b : Wire) : CircuitM (Wire × Wire) :=
  withBlock "HalfAdder" [a, b] (fun (s, c) => [s, c]) do
    let s ← mkXor a b
    let c ← mkAnd a b
    return (s, c)

/-- Full adder: `sum = a XOR b XOR cin`, `cout = majority(a,b,cin)`. -/
def fullAdder (a b cin : Wire) : CircuitM (Wire × Wire) :=
  withBlock "FullAdder" [a, b, cin] (fun (s, c) => [s, c]) do
    let (s1, c1) ← halfAdder a b
    let (s2, c2) ← halfAdder s1 cin
    let cout ← mkOr c1 c2
    return (s2, cout)

/-- `n`-bit ripple-carry adder. `as`/`bs` are the bit-wires of the two
operands (index 0 = least significant bit), `cin` is the incoming carry.
Returns `(sumBits, cout)`. Requires `as.length = bs.length`. -/
def rippleCarryAdder (as bs : List Wire) (cin : Wire) : CircuitM (List Wire × Wire) :=
  withBlock "RippleCarryAdder" (as ++ bs ++ [cin]) (fun (ss, c) => ss ++ [c]) do
    let mut sums : List Wire := []
    let mut c := cin
    for (a, b) in as.zip bs do
      let (s, cout) ← fullAdder a b c
      sums := sums ++ [s]
      c := cout
    return (sums, c)

/-- `n`-bit ripple-carry adder/subtractor using two's complement: when
`sub = false` computes `as + bs`; when `sub = true` computes `as - bs`
(via `as + (~bs) + 1`), reusing one adder chain (the classic XOR-controlled
invertor trick). Returns `(resultBits, cout)`. -/
def adderSubtractor (as bs : List Wire) (sub : Wire) : CircuitM (List Wire × Wire) :=
  withBlock "AdderSubtractor" (as ++ bs ++ [sub]) (fun (ss, c) => ss ++ [c]) do
    let bs' ← bs.mapM (fun b => mkXor b sub)
    rippleCarryAdder as bs' sub

/-- `n`-to-1 multiplexer tree selecting between `inputs` (length `2^k`)
using `k` select bits `sel` (index 0 = LSB of the select code). -/
partial def mkMuxTree (inputs : List Wire) (sel : List Wire) : CircuitM Wire :=
  withBlock s!"MUX{inputs.length}" (inputs ++ sel) (fun w => [w]) do
    go inputs sel
where
  go (inputs : List Wire) (sel : List Wire) : CircuitM Wire := do
    match sel with
    | [] => return inputs.headD 0
    | s :: sel' =>
      let half := inputs.length / 2
      let lo := inputs.take half
      let hi := inputs.drop half
      let a ← go lo sel'
      let b ← go hi sel'
      mkMux2 a b s

end Circuitry
