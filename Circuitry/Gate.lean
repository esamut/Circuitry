/-
Core gate primitives for Boolean circuits.

We keep the set of *primitive* gates tiny (constant, buffer, NOT, AND, OR,
each with arbitrary arity for AND/OR) and let everything else (XOR, NAND,
MUX, ...) be *derived* gates built out of primitives using the circuit
builder (see `Circuitry.Builder` / `Circuitry.Derived`).  This mirrors
how real digital design works: a small standard cell library, and
higher-level "macro blocks" built from it.
-/

import Lean.Data.Json

namespace Circuitry

open Lean (ToJson FromJson)

/-- A primitive gate.  `and`/`or` take an arbitrary (non-fixed) number of
inputs, `not` and `buf` take exactly one, `const` takes none. -/
inductive Prim where
  | const (b : Bool)
  | buf
  | not
  | and
  | or
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

namespace Prim

/-- Human readable name, used for visualization. -/
def name : Prim → String
  | .const b => if b then "⊤" else "⊥"
  | .buf     => "BUF"
  | .not     => "NOT"
  | .and     => "AND"
  | .or      => "OR"

/-- Semantics of a primitive gate applied to a list of input values.
Ill-formed arities (e.g. `not` applied to zero or two inputs) are treated
leniently: `not`/`buf` use the first input (defaulting to `false` if there
is none), which keeps `eval` total and simple to reason about. -/
def eval : Prim → List Bool → Bool
  | .const b, _  => b
  | .buf,    xs  => xs.headD false
  | .not,    xs  => !(xs.headD false)
  | .and,    xs  => xs.all id
  | .or,     xs  => xs.any id

/-- Expected arity, for validation/visualization purposes only. -/
def arity : Prim → Option Nat
  | .const _ => some 0
  | .buf     => some 1
  | .not     => some 1
  | .and     => none  -- variadic
  | .or      => none  -- variadic

end Prim

end Circuitry
