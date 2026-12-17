# Circuitry

A Lean 4 library for defining, generating, visualizing, and formally
verifying Boolean circuits, built on [ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4).

## What it does

1. **Define circuits** out of a tiny primitive gate library
   (`const`/`buf`/`not`/`and`/`or`, AND/OR with arbitrary arity) using a
   monadic circuit builder (`Circuitry.Builder`). A circuit is a
   topologically-sorted netlist (`Circuit`), so evaluation is a simple,
   total, computable left fold (`Circuit.eval`) — great for `#eval`,
   `decide`, and `native_decide`.

2. **Circuit-generating functions**: ordinary recursive Lean functions
   that build circuits of arbitrary size, e.g. `rippleCarryAdder`,
   `adderSubtractor`, `mkMuxTree` (`Circuitry.Generators`).

3. **Define your own gates/blocks** (see `Circuitry.Derived`: `XOR`,
   `NAND`, `NOR`, `XNOR`, `MUX2`, all built from `AND`/`OR`/`NOT`). Every
   named block (built with `withBlock`) is reusable and nests arbitrarily,
   and the library tracks that hierarchy purely as display metadata
   alongside the flat netlist.

4. **Visualize concrete circuits** interactively in the InfoView: open
   `Circuitry/Examples.lean` in VS Code (with the Lean 4 extension) and
   look at the `#visualize` outputs. Every named block shows up as a
   clickable box; clicking it drills into its definition (down to the raw
   gates, drawn as conventional AND/OR/NOT symbols), clicking a breadcrumb
   above the diagram goes back out. Wires can be labeled for display with
   `nameWire`/`nameInputs`/`nameOutputs` (purely cosmetic, no effect on
   evaluation), and the current diagram level can be exported as a
   standalone SVG. This works generically for *any* circuit built with
   the library, not just the ones shipped here.

5. **Interpret and prove**: `Circuitry.Interp` defines `bitsToNat` and
   `bitsToInt` (two's complement). `Circuitry.Correctness` proves:
   * a clean, bit-width-generic correctness theorem for the ripple-carry
     adder *specification* (by ordinary induction, `rcaSpec_correct`);
   * that the actual generated 3-bit netlist agrees with that spec on
     all `8×8×2` inputs (`rca3_agrees_with_spec`, via `native_decide`);
   * the headline result: **the 3-bit ripple-carry-adder circuit,
     interpreted as signed two's-complement integers, correctly adds any
     two numbers in `[-4, 3]`** whenever the true sum doesn't overflow
     that range (`rca3_signed_correct`), plus concrete instances
     (e.g. `(-2) + 1 = -1`) and an overflow example showing the expected
     wraparound.

## Installing

Requires [`elan`](https://github.com/leanprover/elan) (the Lean version
manager) and its bundled `lake` build tool. The toolchain version is
pinned in `lean-toolchain` (`leanprover/lean4:v4.37.0`); running any
`lake`/`lean` command in this directory will have `elan` fetch it
automatically on first use.

```sh
git clone https://github.com/esamut/Circuitry
cd Circuitry
lake build          # builds the Circuitry library (and fetches ProofWidgets4)
```

To interact with the diagrams, open `Circuitry/Examples.lean` in VS Code
with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
installed, and look at the InfoView next to each `#visualize` line.

## Layout

| File | Contents |
|---|---|
| `Gate.lean` | Primitive gates (`const/buf/not/and/or`) and their semantics. |
| `Circuit.lean` | `Circuit` (netlist), `Circuit.eval`, `Circuit.size`. |
| `Builder.lean` | `CircuitM` monadic builder, `withBlock` hierarchy tracking, wire naming. |
| `Derived.lean` | User-defined composite gates (XOR, NAND, MUX2, ...). |
| `Generators.lean` | Half/full adder, ripple-carry adder/subtractor, mux tree. |
| `Interp.lean` | `bitsToNat`, `bitsToInt` (two's complement), `natToBits`. |
| `Correctness.lean` | Correctness proofs (general + concrete `native_decide`). |
| `Layout.lean` | Pure helpers to lay out a `Block` level for drawing. |
| `Schematic.lean` | Net-based orthogonal wire routing and box geometry. |
| `WireRouting.lean` | Low-level routing helpers (crossing jumpers, fanout junctions). |
| `Viz.lean` | The `InteractiveSvg`-based widget, `#visualize` command, SVG export. |
| `Examples.lean` | End-to-end demo tying everything together. |

## `Paper/`: an application of the library

`Paper/` is a worked formalization of a short paper on multi-integer
addition circuit complexity, built using this library. It's **not** part
of the `Circuitry` library target (see `lakefile.toml`) and is not pulled
in by `import Circuitry` — it's a separate `lean_lib` target, built
explicitly:

```sh
lake build Paper
```

* `Paper/Addition.lean` — gate-count bounds and mechanized correctness
  proofs (the generated netlists, not just an abstract spec, are proved
  to compute the right answer) for ripple-carry addition of unequal
  widths, signed negation, and a carry-save-adder tree for summing an
  arbitrary number of operands.
* `Paper/Report.lean` — a readable index of every result in
  `Paper/Addition.lean`, plus `#visualize` diagrams of each circuit
  involved.
