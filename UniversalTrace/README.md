# Universal boundary traces of exact open convex codes

**Main result.** There is a finite exact code realizable by open convex sets in three dimensions with a particular label fixed in advance. In every finite-dimensional open convex realization, a single quadratic projective curve approaches the boundary of that label. On its geometrically spaced samples, direct membership separates every disjoint pair of computably enumerable sets on a suitable arithmetic progression of the sample indices.

* [Theorem and mathematical proof](UniversalTrace.md)
* [Final Lean theorem](GeometricTracks.lean) under the name `GeometricTracks.universal_progressions`
* [Computability results and remaining problems](HierarchyResults.md)

The statement is existential. The curve coefficients can depend on the realization. The progression can depend on the pair of sets. The label and the prime ratio of the full sequence of samples are fixed in advance. The theorem concerns a single exact code. The uniform many-one classification of ordinary exact-code recognition and the corresponding lower bound for c.e. open recognition remain open in this development.

## Verification

All eight new modules were compiled locally under Lean 4.33.1 for Windows with warnings treated as errors. Each was then replayed by `leanchecker --verbose` with exit status 0, relative to its imported modules. Every axiom report listed only `propext`, `Classical.choice`, and `Quot.sound`. The reports are printed by the source files. This run used the existing compiled prerequisites and the Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`. A replay of a module does not rebuild or audit all of Mathlib. No claim of external peer review or priority is made.

| Module | Main contribution | Compiler output | Kernel replay |
|---|---|---|---|
| [EffectiveUpper](EffectiveUpper.lean) | Uniform arithmetic upper bound for effective recognition | [axioms](EffectiveUpper.log) | [replay](EffectiveUpper.replay) |
| [BinaryExtension](BinaryExtension.lean) | Computable binary extension and its many-one classification | [axioms](BinaryExtension.log) | [replay](BinaryExtension.replay) |
| [TrackedTape](TrackedTape.lean) | Primitive recursive reference colourings and finite alarms | [axioms](TrackedTape.log) | [replay](TrackedTape.replay) |
| [MultipleRows](MultipleRows.lean) | Fixed template, simultaneous rows and base projection | [axioms](MultipleRows.log) | [replay](MultipleRows.replay) |
| [EffectiveBoard](EffectiveBoard.lean) | Effective full and partial runs, with arbitrary delay | [axioms](EffectiveBoard.log) | [replay](EffectiveBoard.replay) |
| [OrbitRead](OrbitRead.lean) | Extraction from every realization and the union version | [axioms](OrbitRead.log) | [replay](OrbitRead.replay) |
| [SingleLabel](SingleLabel.lean) | One extra convex label and the normalized curve | [axioms](SingleLabel.log) | [replay](SingleLabel.replay) |
| [GeometricTracks](GeometricTracks.lean) | Arithmetic progressions in a single boundary trace | [axioms](GeometricTracks.log) | [replay](GeometricTracks.replay) |

The ten local prerequisites are included as source files. Three, Hierarchy, SimplexFixedPoint, Cover, Tables, Complete and Statements match the previously released three-dimensional development. Stabilization, Locality and Compiler come from the single-code work. SimplexFixedPoint contains adapted upstream material. See [the attribution](third-party/NOTICE) and [the upstream license](third-party/Brouwer-LICENSE).

## Reproduction

The archive includes a pinned Lean toolchain declaration, the Mathlib revision, all local Lean sources, a verification script and checksums. In a fresh unpacked directory with Elan, Git, and Python 3 available, run

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py
```

For a compilation pass alone add `--compile-only` to the last command. The verification script checks the supplied source and log hashes, places this directory on the Lean search path, rebuilds the modules in dependency order, and by default replays them. The checksum pass was run on the package. The clean-room download and full rebuild flow has not been run separately. The supplied logs come from individual local invocations of those compiler and checker commands.

