# Exact open convex codes

Research draft and Lean proof distribution · December 2026

An input is one finite code including the empty word. A realization must produce exactly those incidence patterns on all of Euclidean space, including boundary points. Effective means that a single partial recursive program enumerates tagged rational open balls whose unions give all labels.

| Recognition problem | Each fixed dimension at least three | Existence in some finite dimension |
| --- | --- | --- |
| Ordinary open convex realization | $\Sigma^0_2$-complete | $\Sigma^0_2$-complete |
| Effective open convex realization | $\Sigma^0_3$-complete | $\Sigma^0_3$-complete |

Completeness uses computable many-one reductions. The unrestricted problem allows every finite dimension. The proof does not assume that every realizable code has a model in dimension three.

## Reading the proofs

1. [Exact recognition of open convex neural codes](Recognition.md) presents both classifications, the simultaneous reduction, and the three computability arguments. See [definitions](RecognitionTypes.lean), [main theorems](MainTheorems.lean), and the [instantiation of the three obligations](ConvexRecognition.lean).
2. [Realization spectra of effectively closed classes](PathSpectra.md) studies the information needed to present a realization of an individual code. See [the spectrum theorem](PathSpectrum.lean) and [a maximal information requirement](OracleThreshold.lean). The choice of one code for a specified closed class is existential. Neither theorem supplies a table of a particular hardest code or a computable choice for every input class.
3. The [geometric appendix](OneCode.md) and [arithmetic appendix](Arithmetic.md) are historical texts. The present proofs resolve the three open obligations in the second appendix. [RowAvoidance](RowAvoidance.lean) is an additional abstract lemma for a possible uniform construction. It is separate from the two classifications.

## Verification

[ReviewComplete.lean](ReviewComplete.lean) imports all 168 proof modules. Its [output](ReviewComplete.log) prints definitions, statements and axiom reports for 15 selected results. The only dependencies in these reports are `propext`, `Classical.choice` and `Quot.sound`. This distribution adds 132 proof modules to the 36 in the Arithmetic release. The joint audit is one additional Lean file.

The [machine-readable audit](audit.json) lists the sources in dependency order, the imports and the hashes of the source, compiler log and replay log for each module. The first 65 proof modules, including the two classifications in [ConvexRecognition](ConvexRecognition.lean), were rebuilt and replayed in an isolated project directory. The remaining entries use per-module compilation and replay with previously built dependencies. An additional source rebuild extended the binary comparison to the first 128 modules, including [MainTheorems](MainTheorems.lean). All 128 compiled objects matched the corresponding development objects byte for byte. The audit marks these with `isolated_object_matches`. The object hashes document this comparison on the original system. Reproduction on a different platform does not require identical binaries. A compiler log may be empty when a module produces no messages. Lean's `leanchecker` replays declarations relative to imported modules using Lean's own kernel. It shares a trust base with Lean. No precompiled project objects are distributed.

### Reproduce

Extract the archive and work inside the directory containing this file. The first command needs only Python 3 and checks the supplied files, dependency order, replay records and selected axiom reports offline. It does not run Lean.

```sh
python verify.py --hashes-only
```

For a fresh build, use Python 3, Git and Lean with Lake and `leanchecker` on the path. The [toolchain](lean-toolchain) specifies Lean 4.33.1. The [Lake configuration](lakefile.toml) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Fetching the dependencies and cache requires network access. Run these commands from the same directory.

```sh
lake update
lake exe cache get
lake env python verify.py
```

The verifier copies project sources to a temporary directory, treats compiler warnings as errors, checks the selected axiom reports and runs a separate replay for each module. Allow substantial time for repeated imports of Mathlib. Use `lake env python verify.py --compile-only` to omit the fresh replay pass. The checksums in [SHA256SUMS](SHA256SUMS) detect changes relative to the bundled manifest. Authenticity of the manifest must be established separately.

## Provenance and scope

This package builds on the [public Arithmetic snapshot](https://github.com/holy-liu/open-convex-codes/tree/f8574d1413e5d8ffdfb316347908c2ea226706af/Arithmetic). The [original LeftToSolve discussion](https://github.com/lefttosolve2/open-math-agents/pull/390359#issuecomment-8172499470) concerns that earlier release. See the source headers, [notices](third-party/NOTICE), [license](third-party/LICENSE) and [Brouwer license](third-party/Brouwer-LICENSE) for inherited material.

Developed with OpenAI Codex. These are local formal checks of the stated definitions. The English manuscripts are for review. Historical priority, external acceptance and the interpretation of the formal definitions require separate evaluation.
