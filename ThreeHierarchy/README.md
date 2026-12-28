# Open convex codes from dimension three on

Start with [Statements.lean](Statements.lean) for the exact statements and [ProofGuide.md](ProofGuide.md) for the English mathematical argument.

**Verified scope.** Undecidability in dimension three. Neither positive nor negative instances are computably enumerable in any fixed dimension at least three. Recognition is $\Sigma^0_2$-complete under disjunctive truth-table reductions in each such dimension and without a dimension bound. The reduction asks a finite list of questions and takes their disjunction. The stronger many-one reduction to a single exact code is outside this verification.

## Checking locally

The build used Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory in a fresh environment with Elan, Git and Python 3 available, run

```sh
lake update
lake exe cache get
lake env python verify.py
```

The Python helper invokes the compiler and leanchecker sequentially. The original verification invoked the same tools directly against a local Mathlib checkout. The fresh-install flow has not been separately tested. Build the files in the order shown below. For manual builds include the current directory and the Mathlib dependencies on LEAN_PATH.

| Module | Main role |
|---|---|
| Three | Three-dimensional section, calibration, computation and undecidability |
| Hierarchy | Tail condition, input row and primitive recursive finite-list lower bound |
| SimplexFixedPoint | Adapted upstream simplex theorem |
| Cover | Uniform cover estimate and representation by continuous functions |
| Tables | Finite meshes, compactness and the all-resolution criterion |
| Complete | Primitive recursive test and equivalence to the original input |
| Statements | Public theorem statements with explicit quantifiers |

See [Verification.md](Verification.md) and [the axiom reports](Statements.log). The original code definitions follow the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/9f94bbb6cadacd6d0ab98b96b077c74b5385dde9/statements/neural-code-convexity-decidable.lean) with formatting changes and new theorems. Its [notice](third-party/NOTICE) and [license](third-party/LICENSE) are included. The [simplex source](SimplexFixedPoint.lean) combines PathComponents, Scarf, ScarfPath, Simplex and Brouwer from math-xmum/Brouwer at revision `0733484a2d5abc562d22dadd403e8a9006730448`. It includes compatibility edits for path concatenation, compactness, simplification and section boundaries. See its [MIT license](third-party/Brouwer-LICENSE).

This local package was developed with AI assistance. Formal checking does not establish priority or confer peer review. No platform submission is implied.
