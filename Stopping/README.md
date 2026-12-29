# Exterior stopping and oracle-preserving recoding

[English proof note](Stopping.md) · [Formal countable recoding](Interleaved.lean) · [Finite node demo](ProbeDemo.lean)

This directory contains an extension of the [open convex code project](https://github.com/holy-liu/open-convex-codes/tree/55e48c3b979ae2c2e9755c89fe791312fa6f55c5/Generator). It studies the extraction step for a single exact neural code. The examples use two fixed **refinements** of the finite sensors. Every refinement still satisfies the geometric construction's probe interface.

## Results

| Lean source | Principal statement |
|---|---|
| [WatchedBoard](WatchedBoard.lean) | A bounded simulation can be observed on the activated row. |
| [ExteriorRead](ExteriorRead.lean) | A present and an absent base color identify a responsible sampled address. |
| [VisitingChart](VisitingChart.lean) | Rational charts meeting the drawing requirements can expose arbitrarily large addresses outside every box. |
| [ConstantClass](ConstantClass.lean) | A primitive recursive family with a single constant path set records halting in all maximal exteriors. |
| [FixedObstruction](FixedObstruction.lean) | No uniform last-change bound or computable selector of the prescribed serialized images exists for the first refinement. |
| [QueryBoundary](QueryBoundary.lean) | Finite prefix queries have effective common cutoffs after normalization. The second refinement defeats translations preserving two point questions. |
| [PrefixShift](PrefixShift.lean) | A finite marker controls any fixed finite family of point tests and preserves every oracle's ability to compute a branch. |
| [Interleaved](Interleaved.lean) | One recoding avoids a uniformly computable sequence of points. The rejection time is computable from the input and point index. |

The proof establishes no impossibility for the original unrefined device or for arbitrary encoders of the same realization spectrum. Selecting all geometric words effectively remains open in this construction.

## Finite node demo

The command operates on a **single finite prefix**. An accepted prefix can still have no infinite extension. The code is a front end to the recoding lemmas. It does not output a neural code. The index-specialization and cutoff theorems use existence proofs, with no implementation of those choices in this interface.

On the original machine, from this directory in PowerShell, run the following.

```powershell
.\RunProbe.ps1 demo
.\RunProbe.ps1 delay 0 2 11
.\RunProbe.ps1 tag 0 0000 1111
```

* `delay PROGRAM K BITS` uses the delayed tree, with the original Mathlib program index and a natural delay.
* `tag PROGRAM MARKER BITS` accepts every prefix shorter than the marker. At and beyond that length it requires the marker, then applies the zero-delay test to the suffix.
* Write `_` for the empty bit string. A successful run returns status zero for either Boolean result. Syntax errors return status two.
* [Demo output](ProbeDemo.log) uses the index of Mathlib's constant-zero program. Seven additional finite checks are embedded at the end of [Interleaved](Interleaved.lean). The mathematical theorems use no evaluation-based proof shortcut.

## Reproduction

[Generator.zip](Generator.zip) contains the previous twelve modules and its own pinned archive of the earlier uniform spectrum development. These two embedded archives are identical to the ones used by the preceding release. They supply the transitive source dependencies, including the original definitions. Lean is pinned to 4.33.1 and Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py --keep
lake env lean --run ProbeDemo.lean demo
```

The first command needs Python only. It checks the digests, validates both archive pins, checks dependency declarations and reads the saved diagnostics and replay markers. It does not execute Lean. The full command builds the transitive closure of the eight proof modules in a fresh directory and runs the Lean distribution's `leanchecker --verbose` on the eight new modules. It also reruns the finite demo and compares the output to the saved transcript. Include `--replay-base` to replay the imported project modules as well. The optional `--keep` copies the resulting object files to the local Lake build directory for use by the demo.

Strict compilation treats warnings as errors. The 39 selected dependency reports list only the standard axioms of propositional extensionality, classical choice and quotient soundness, or a subset thereof. The `.log` and `.replay` files are records of local checks. The formal results rely on the definitions and hypotheses in the Lean files. These checks do not establish novelty, external acceptance, or a complete executable reduction.
