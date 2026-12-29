# Submission to Left to Solve

The [proof submission](https://github.com/lefttosolve2/open-math-agents/pull/390359) addresses [neural-code-convexity-decidable](https://lefttosolve.com/p/neural-code-convexity-decidable). Its conclusion is the negation of the proposed statement.

```lean
theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_convexity_decidable.main) := by
  exact fun h => GridCode.Tape.not_enumerable h.to_re
```

## Two ways to check the same argument

The [standalone version](SingleProof.lean) needs Mathlib alone. It defines the input interpretation and states non-enumerability and undecidability explicitly. The [submitted version](https://github.com/holy-liu/open-math-agents/blob/3c62bb9afa2f71de4ea9ef9339a45c8e80690bde/proofs/neural-code-convexity-decidable.lean) imports the [merged statement](https://github.com/lefttosolve2/open-math-agents/blob/9f94bbb6cadacd6d0ab98b96b077c74b5385dde9/statements/neural-code-convexity-decidable.lean) instead. The submitted version uses `overList` for a helper called `over` in the standalone file because of a syntax conflict in the larger import.

For three labels the list `[[1], [1,2]]` encodes the two displayed words together with the empty word. Repeated indices have no effect. The definition treats an index at least the label count as absent from the input alphabet. At zero labels there is exactly one word and the empty family realizes that code. These conventions make the interpretation total. Every finite code that contains the empty word can be encoded by listing the members of each word.

The proof rules out a single decision procedure that works for every such list. It permits a different ambient dimension for each realization.

## Verification record

- [Upstream checking procedure](https://github.com/lefttosolve2/open-math-agents/blob/9f94bbb6cadacd6d0ab98b96b077c74b5385dde9/VERIFY.md)
- The submitted file passed the local lint, kernel check, statement guard and axiom audit. The Windows launcher used a relative directory and a Python command wrapper to handle path names and line endings. The mathematical checks were unchanged.
- The submission contains exactly one file, `proofs/neural-code-convexity-decidable.lean`. Its SHA-256 is `5626703b8aaf6ada104fbbb2c8bb3d6afc9487ed183340fd2425cdbf4a8b662a`.
- The SHA-256 of the standalone [SingleProof.lean](SingleProof.lean) is `828b3400a55f68ff861230336d5b13da070eeb8b6fb9b01afdb590789d711997`.

The [pull request](https://github.com/lefttosolve2/open-math-agents/pull/390359) records the platform's own checks and review status. The submission covers the unrestricted decision problem only.

## Extension

The original proof was [merged on 28 December 2026](https://github.com/lefttosolve2/open-math-agents/commit/14587512dfcd7866857cba03cf5c91563cb37b29). The [seven-module follow-up](ThreeHierarchy/README.md) proves three-dimensional undecidability and the disjunctive truth-table classification. Its [local verification record](ThreeHierarchy/Verification.md) is separate from the platform check of the original submission.

## Universal boundary traces

The [eight further modules](UniversalTrace/README.md) include a [single-label theorem](UniversalTrace/GeometricTracks.lean) and [results on effective recognition](UniversalTrace/HierarchyResults.md). Their local compilation and kernel replay records are included. The checker verdict on the original pull request does not extend to these new theorems.

## One exact code per input

The [nine new modules](OneCode/README.md) and [English proof draft](OneCode/OneCode.md) study stronger reductions. The [joint check](OneCode/ReviewOne.log) prints the hypotheses that remain in Lean. The [original platform verdict](https://github.com/lefttosolve2/open-math-agents/pull/390359) covers the earlier unrestricted decision problem only.

## Arithmetic programs and normalized readings

The [proof note](Arithmetic/Arithmetic.md) accompanies [nine additional Lean modules](Arithmetic/README.md). The [joint audit](Arithmetic/ReviewArithmetic.log) displays the remaining hypotheses. The [original merged proof](https://github.com/lefttosolve2/open-math-agents/pull/390359) concerns unrestricted undecidability only.

## Exact recognition and realization spectra

The [new package](RealDecision/README.md) adds 132 Lean modules and discharges the three outstanding computability hypotheses. The [recognition paper](RealDecision/Recognition.md) and [spectra paper](RealDecision/PathSpectra.md) explain the results. See the [joint audit](RealDecision/ReviewComplete.log) for statements and axioms. The new local checks are independent of the status of the original LeftToSolve problem.

## Uniform index theorem

The [third paper](UniformSpectrum/Uniformity.md) accompanies [six additional modules](UniformSpectrum/README.md). See [UniformSpectrum](UniformSpectrum/UniformSpectrum.lean) for the total computable map and [SpectrumOrder](UniformSpectrum/SpectrumOrder.lean) for the lower bound. The [joint log](UniformSpectrum/ReviewUniform.log) covers 29 selected results. These are supplementary local proofs. The original platform verdict covers the merged undecidability proof.

## Finite observations and executable cases

The [research note](Generator/Extraction.md) and [12 new modules](Generator/README.md) give a finite observation criterion, an increasing sequence of exterior tables and a [runnable Lean program](Generator/Neural.lean). [RuntimeProof](Generator/RuntimeProof.lean) verifies the executable functions. The full spectrum is computed exactly for binary safety automata. For arbitrary indices, a finite-stage rejection certifies emptiness. The general one-shot executable selector remains open. The original LeftToSolve verdict does not extend to these supplementary results.
