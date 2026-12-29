# Uniform realization spectra of exact open convex codes

Local proof distribution · December 2026 · Developed with OpenAI Codex

[Read the new paper](Uniformity.md) · [View the joint audit](ReviewUniform.log) · [Inspect the verification manifest](audit.json)

## Results

One total computable function maps each index of a co-c.e. predicate on binary prefixes to a finite exact code. For every oracle and dimension, an oracle presentation exists exactly when the dimension is at least three and the oracle computes an infinite allowed path. This also handles empty classes. A fixed finite background is selected before any input is received. The proof establishes existence of the computable function without extracting a standalone program with explicit numerical constants.

The same construction preserves and reflects Muchnik comparison. An independent lower bound shows that every computable selector with even a weaker correctness guarantee must have unbounded label count on indices that forbid no strings.

## Guide to the six new modules

| Module | Main purpose |
| --- | --- |
| [GatedSquares](GatedSquares.lean) | Compile the family of quadratic systems and protect finitely many observations. |
| [IndexedReadout](IndexedReadout.lean) | Demand a marked root on a selected layer and recover the path data from a presentation. |
| [ExteriorRows](ExteriorRows.lean) | Stabilize the exterior alphabet and exclude additional words. |
| [ComputedTable](ComputedTable.lean) | Compute the exact table before choosing a path. |
| [UniformSpectrum](UniformSpectrum.lean) | Prove the uniform index theorem with the ordinary, effective and oracle conclusions. |
| [SpectrumOrder](SpectrumOrder.lean) | Translate indices, compare degrees and prove the lower bound on the number of labels. |

The interpretation of finite instances is given in [RecognitionTypes](RecognitionTypes.lean). See [OracleModels](OracleModels.lean) for relative presentations. In [ReviewUniform](ReviewUniform.lean) the 29 selected axiom reports include the underlying recognition and fixed-class results. The claims left open in the older papers reflect their original dates.

## Reproduce

The archive contains 174 proof modules and one joint audit with their logs. The 168 older modules come from the [public snapshot](https://github.com/holy-liu/open-convex-codes/tree/0d8cea15577522266883721bbe50937c3428b4c8/RealDecision). The six additions and the joint audit used the precompiled dependencies. The verifier supports a fresh source build and replay in dependency order. Binary hashes in the manifest record the original build environment. No precompiled project files are distributed.

Inside the extracted folder, check the hashes, imports, replay records and selected axiom reports with Python 3.

```sh
python verify.py --hashes-only
```

For a fresh build, install Lean 4.33.1 with Lake and leanchecker, Python 3 and Git. The [Lake file](lakefile.toml) pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`. Network access is required for dependency downloads. The full build can take hours.

```sh
lake update
lake exe cache get
lake env python verify.py
```

Use `lake env python verify.py --compile-only` to skip the new replay pass. The offline option checks stored evidence only. Lean's own kernel is used for replay relative to the imports. All selected results report only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

The [recognition manuscript](Recognition.md) and [fixed-class manuscript](PathSpectra.md) supply the preceding arguments. They refer to an earlier verification boundary. The new proof addresses the uniformity question in the final section of the fixed-class manuscript. The prior [LeftToSolve supplement](https://github.com/lefttosolve2/open-math-agents/pull/390359#issuecomment-8177604406) links to that earlier public release. The uniform extension is a local research draft. See the source headers and the [notice](third-party/NOTICE), [license](third-party/LICENSE) and [Brouwer license](third-party/Brouwer-LICENSE) for inherited material.
