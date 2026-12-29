# Rational charts, arithmetic programs and normalized readings

[Proof note](Arithmetic.md) · [Formal boundary](Arithmetic.md#6-formal-boundary) · [Joint audit](ReviewArithmetic.log) · [Checksums](SHA256SUMS)

This supplementary package advances the many-one reductions for two open convex code recognition problems. **Both final classifications are conditional.** The ordinary result requires a decision procedure for a four-input real arithmetic language. The effective result also requires two statements about a common coefficient field. The code provides no external decision oracle or extra axiom. The precise assumptions appear in the printed theorem types.

## New modules

| File | Main result | Logs |
| --- | --- | --- |
| [RationalSetup](RationalSetup.lean) | Rational calibration, rational charts and one prescribed joint code | [Lean](RationalSetup.log) · [Replay](RationalSetup.replay) |
| [FieldProgram](FieldProgram.lean) | Computable construction of arithmetic programs, including variable-length conjunctions | [Lean](FieldProgram.log) · [Replay](FieldProgram.replay) |
| [WordCompiler](WordCompiler.lean) | Compilation of the entire word, including every absent label and all slots | [Lean](WordCompiler.log) · [Replay](WordCompiler.replay) |
| [ArithmeticBridge](ArithmeticBridge.lean) | Ordinary classification conditional on the arithmetic decision, and program construction for effective inputs | [Lean](ArithmeticBridge.log) · [Replay](ArithmeticBridge.replay) |
| [BallCompiler](BallCompiler.lean) | Tagged enumeration using sound local tests and projected cubes | [Lean](BallCompiler.log) · [Replay](BallCompiler.replay) |
| [OpenLabels](OpenLabels.lean) | Effective realizations of successful runs under the arithmetic hypothesis | [Lean](OpenLabels.log) · [Replay](OpenLabels.replay) |
| [SliceField](SliceField.lean) | Exact affine slices over a subfield and cancellation of the unknown scale | [Lean](SliceField.log) · [Replay](SliceField.replay) |
| [NormalizedRead](NormalizedRead.lean) | Reduction to finitely many normalized coefficients and the joint conditional theorem | [Lean](NormalizedRead.log) · [Replay](NormalizedRead.replay) |
| [FiniteSigns](FiniteSigns.lean) | Finite sign observations force arbitrarily small diameter without a prior bound | [Lean](FiniteSigns.log) · [Replay](FiniteSigns.replay) |

## Reproduction

Each new module was compiled individually with Lean 4.33.1 on Windows, warnings treated as errors. Each was replayed with `leanchecker --verbose` relative to its imports. All nine compiles and nine replays returned exit code zero. The [joint import](ReviewArithmetic.lean) was checked separately. Its eight selected declarations report only `propext`, `Classical.choice` and `Quot.sound`. Explicit theorem arguments remain assumptions even when the axiom report has only these entries.

The 27 prerequisites are included from the [previous public package](https://github.com/holy-liu/open-convex-codes/tree/7a4aa5d79a6ff0ffc8054f2d7cf9ea98384b40bb/OneCode). This run reused the existing compiled prerequisites. The rebuild script also supports compiling and replaying the full prerequisite chain. See the [dependency pin](lakefile.toml), [prior draft](OneCode.md), [notices](third-party/NOTICE), [license](third-party/LICENSE) and [Brouwer license](third-party/Brouwer-LICENSE).

With Python 3, Lean and Lake available, run these commands in the extracted directory.

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py
```

The hash check works offline. The next two commands prepare Mathlib and may download dependencies. The full run compiles the 36 theorem modules, checks the joint import, and replays each module. Use `lake env python verify.py --compile-only` to skip the replay phase.

This research was developed with OpenAI Codex. This package does not claim independent peer review, external acceptance or historical priority.
