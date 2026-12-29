# Joint exterior certificates, path classes and presentation size

[Uniform separation theorem](UniformSeparation.md) · [Main Lean statement](UniversalGrowth.lean)

[Size lower bound](PresentationCost.md) · [Nine classes](FiniteProfiles.md) · [Switching proof](EveryPresentation.lean) · [Classification proof](NineClasses.lean)

[English proof](Joint.md) · [Exact exterior theorem](EffectiveExterior.lean) · [Uniform reduction](RawSpectrum.lean) · [Concrete output specification](ExplicitSpectrum.lean) · [Rebuild script](verify.py)

A finite test determines the entire exterior image of a new relay board. For every protected finite prefix one extension realizes all the accepted words at once. The construction permits a different board from the two refined devices in the stopping examples. Their obstructions still apply to the images specified there.

## Where to read the claims

| Question | Main declarations |
|---|---|
| Which samples can coexist? | [RelayBoard.feasible_iff_tables and realise](RelayRealise.lean), [shift_exists](RelayShift.lean) |
| Why are there finitely many address patterns to consider? | [compare_active](ProjectionPairs.lean), [progression_cover](RelayCover.lean) |
| What is the stopping condition? | [RayDecision.least_cutoff](RayDecision.lean), [Observation.exact_table](RelayObservation.lean), [effective_exterior](EffectiveExterior.lean) |
| Is there a computable selector with the required spectrum? | [RelayReduction.raw_uniform](RawSpectrum.lean) |
| What is the fixed path machine? | [55 pins](PrefixPorts.lean), [prime axes](ExplicitAxes.lean), [necessity and completeness](PrefixBridge.lean) |
| Which assumptions still enter the concrete output theorem? | [Calibrated and atlas](ExplicitAtlas.lean), [Print](PhysicalLabels.lean), [ExactBoard.correct](ExplicitSpectrum.lean) |
| Which real-arithmetic algorithms execute? | [Projection](ExecutableProjection.lean), [ray decision](ExecutableRay.lean), [terms](ArithmeticTerms.lean), [tests](ArithmeticTests.lean) |

This release distinguishes existence of a computable reduction from executable assembly of a list. The fixed-machine correctness theorem takes a calibrated chart, a stability proof and a conforming printout. The executable real tests form one component. This snapshot does not include a command that prints a neural code for an arbitrary index.

## Reproduction

The archive includes 79 proof modules, 79 compilation logs, 79 independent replay logs and 201 declarations with printed axiom dependencies. The files were checked incrementally with Lean 4.33.1, warnings treated as errors, and replayed with Lean's `leanchecker`. The axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. [RayCore](RayCore.lean) contains definitions, with its correctness results in [RayReport](RayReport.lean).

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py --keep
```

The first command uses Python alone. It checks saved hashes and diagnostics, validates the nested archives and constructs the import plan. It performs no theorem checking. The last command builds the 243 required modules in a fresh directory, one at a time, and replays all 79 modules in this directory. It also reruns two arithmetic examples and compares their output with [TestRays.log](TestRays.log) and [TestTerms.log](TestTerms.log). Add `--replay-base` to replay dependency modules as well. The optional `--keep` flag copies the resulting object files into the local Lake library. Allow substantial time and disk space.

[Mathlib](lakefile.toml) is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. [Generator.zip](Generator.zip) embeds the previous uniform spectrum archive with the earlier geometry, computability proofs and third-party notices. The verifier checks both archive digests before extracting Lean sources. The saved logs record the incremental checks on the development system. They do not certify a fresh build on another system.
