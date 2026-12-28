# Undecidability of open convex neural codes

**Can an algorithm decide whether a finite neural code can be realized by open convex sets in some finite dimension? No.** This repository contains a Lean proof for the exact-word formulation with the empty word included.

A point determines a word by listing *all* sets that contain it. A realization must produce exactly the input words, with no extra words. The dimension is allowed to depend on the code. This distinction matters because the planar problem is decidable.

## What Lean verifies

- **Non-enumerability.** No program can enumerate exactly the positive instances. The theorem is `OMA.S_neural_code_convexity_decidable.not_re`.
- **Undecidability.** Consequently no algorithm can always decide the problem. The theorem `OMA.S_neural_code_convexity_decidable.main` negates the proposed decidability statement in the [Left to Solve problem](https://lefttosolve.com/p/neural-code-convexity-decidable).

The proof turns a hypothetical enumeration into an enumeration of nonhalting inputs. It uses a finite family of local constraints. Distinct primes encode the coordinate directions. Open convex sets force the different orders of the coordinate steps to agree at the very same point in the ambient space.

| Resource | Contents |
| --- | --- |
| [SingleProof.lean](SingleProof.lean) | Complete standalone formalization with Mathlib imports |
| [Left to Solve PR #390359](https://github.com/lefttosolve2/open-math-agents/pull/390359) | [Exact submission, statement and file hashes](Submission.md) |
| [LeanProof.md](LeanProof.md) | Guide to definitions, lemmas and reductions |
| [Lean/](Lean/) | The same argument divided into 46 modules |
| [checks.txt](checks.txt) | Local compilation, axiom reports and kernel replay |
| [Research manuscript](OpenConvexCodes.pdf) | A geometric exposition and further conjectured results with proposed proofs |

The standalone file passed compilation and a separate `leanchecker` replay of its declarations. Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The [build configuration](lakefile.toml) pins the Mathlib revision used locally. With Lean 4.33.1 and the matching Mathlib dependencies installed, run the following from this directory.

```sh
lake update
lake exe cache get
lake env lean -j 3 -DwarningAsError=true -o SingleProof.olean SingleProof.lean
```

The modular and standalone files define the same declarations. Compile them separately.

## Scope of the manuscript

The [23-page manuscript](OpenConvexCodes.pdf) is an English research draft for independent review. It uses a different calibration and computation from the Lean proof. The formal construction uses six coordinates in the positive direction and handles arbitrary finite ambient dimension in the reverse direction. The manuscript's fixed-dimension results, the non-enumerability of negative instances, and the classifications by computational complexity and effectiveness **are outside the scope of the checked Lean theorems**.

See the [manuscript notes](Manuscript.md) for the proposed stronger results, reproduction instructions for the finite tests, and a page-by-page guide. [Markdown](Undecidability.md) and [Typst](OpenConvexCodes.typ) sources are provided.

## Context and credit

Published by [holy-liu](https://github.com/holy-liu) with substantial AI assistance from OpenAI Codex. This work is offered for independent scrutiny. No priority, platform acceptance or peer review is claimed.

- [Chen, Frick and Shiu, Question 4.5](https://arxiv.org/abs/1803.11516) and [Kunin, Lienkaemper and Rosen](https://arxiv.org/abs/2002.03542) give the motivating problem and background.
- [Bukh and Jeffs](https://arxiv.org/abs/2207.06290) establish decidability in the plane.
- [I. D'Ambrosio, Hexagon 2612.05265v1](https://hexagonmath.org/2612.05265v1) supplies the starting ideas for the pencil, calibration and projection arguments.
- The formal input definitions in the standalone and modular versions reproduce the content of the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/9f94bbb6cadacd6d0ab98b96b077c74b5385dde9/statements/neural-code-convexity-decidable.lean) with formatting changes and a negative conclusion. See the original [notice](third-party/NOTICE) and [Apache 2.0 license](third-party/LICENSE) for the upstream material.
