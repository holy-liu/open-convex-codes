# A formal negative answer to the convex-code decision problem

**Status on 28 December 2026.** Lean proof for review. The single-file version uses only Mathlib imports. No platform acceptance, priority or peer review is claimed.

## Exact target

[SingleProof.lean](SingleProof.lean) is self-contained given Mathlib. Go to the last theorem, `OMA.S_neural_code_convexity_decidable.main`. The preceding theorem `not_re` implies it.

```lean
theorem not_re : ¬ REPred
    (fun p : ℕ × List (List ℕ) => IsConvexCode (codeOf p.1 p.2))
theorem main : ¬ ComputablePred
    (fun p : ℕ × List (List ℕ) => IsConvexCode (codeOf p.1 p.2))
```

The two lines are statements, with the proof terms in the linked file. The underlying definitions appear in the section named `BoardCode`. They use the encoding of the [LeftToSolve question](https://lefttosolve.com/p/neural-code-convexity-decidable). A word is the exact set of all labels containing a point. The ambient space is the whole Euclidean space in an existentially quantified natural dimension. Every label must be open and convex. Indices outside the specified range have no effect. The empty set is included automatically. These are important distinctions from questions about the nerve, arbitrary good covers, closed sets and a prescribed plane.

## Checking

Use Lean 4.33.1 and Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`. With these dependencies built, put the file in the project root and run

```sh
lake env lean -j 3 -DwarningAsError=true -o SingleProof.olean SingleProof.lean
```

The single file passed compilation with warnings treated as errors. A separate invocation of `leanchecker --verbose SingleProof` replayed its declarations against the Mathlib imports and exited with status 0. This checks the declarations with Lean's own kernel. It does not independently verify Mathlib or assess the originality of the theorem.

The axiom reports for both final statements contain exactly `propext`, `Classical.choice` and `Quot.sound`. The independent module build order, commands and reports are in [checks.txt](checks.txt). The two source layouts define the same names and should be checked separately. Neither uses a sample of real points as a substitute for universal quantification.

## Proof guide

Read in this order to trace the reduction back from the result. The key implication is that an enumeration of realizable codes would enumerate the complement of the halting set.

1. **Halting and finite local constraints.** In `TapeBasic` through `TapeHalt`, the grid consists of finitely supported sequences of natural numbers. A finite alphabet labels the grid. A permissible copy agrees at the origin and uses only ordered adjacent pairs seen along the same axis in a reference labeling. The reference is unchanged by steps on all sufficiently high axes. For each computably enumerable set $P$, the construction marks a designated site for input $e$ in every copy if $P(e)$ holds. The reference copy marks it exactly when $P(e)$ holds. No converse for arbitrary copies is used.
2. **Primitive recursion.** Equality of two coordinates is forced by a diagonal and an intermediate flag. Projection adds a flag constant along the eliminated axis. The step in `Force.iterate` uses a clock, an output coordinate and a temporary coordinate. A separately forced equality copies the old output. The update is then checked after freeing the output coordinate. This matters because two neighboring pairs may have different reference witnesses. `Graph.of_prim` handles all constructors of Mathlib's `Nat.Primrec'`. The conversion to a computably enumerable event uses bounded evaluation of an actual partial recursive code.
3. **Prime axes.** `TapeAxes` and `TapeBridge` select distinct primes for a finite initial segment of the axes. At integer $m$ the reference labeling reads the exponents of the primes. The reverse substitution uses the product of the selected prime powers. Multiplication and coordinate increase commute exactly. The rule at the site $k_0^e$ requires the *absence* of a halting mark. When the machine does not halt there is a valid full run. Any valid partial run forces nonhalting.
4. **Finite templates and lists.** `BoardSpec` encodes a constant base alphabet and $e+1$ copies of a second alphabet. Each point's membership pattern must pass fixed tests on the base and first slot, each neighboring pair of slots, and the last slot. A coverage condition is imposed on the set of base patterns. `BoardCode` and `BoardSerial` pass in both directions between this condition and the existence of a realizable ordinary list of exact words. `BoardCheck` proves that testing the finite constraints is primitive recursive. `BoardEnumerate` converts an assumed enumeration of positive codes into an enumeration of accepted lengths.
5. **Why fixed tables suffice.** A single universal computation is fixed before the variable input $e$ is supplied. Each relation on the fixed finite alphabets is primitive recursive after encoding, even if the proof chooses its finite truth table nonconstructively. One table works for all $e$. The argument never calls a convexity oracle to synthesize that table, never assumes that an infinite run can be computed and never changes the fixed table with $e$.
6. **Geometric realization.** `GridModel`, `GridOpen`, `WideModel`, `WidePlane`, `BoardState` and `BoardLogic` define open convex regions around a polygonal interpolation of the parabola. The thickness depends on the largest of the finitely many prime dilations. Outside the exceptional region every carrier point has a unique nearby index and a unique color. A mixed transport lemma compares the predecessor's color with the current color even when the two labeling functions differ.
7. **Calibration in arbitrary dimension.** The `Pen` files use linear separators and a six-line configuration to force positive dependence. Two auxiliary real coordinates normalize addition of linear forms, including dependent pairs. The construction requires only finitely many tests. The four common lifts are obtained on appropriate slices of the sign arrangement. Each lift is in the closure of all the sets needed for its update. This proof builds on the pencil, calibration and projection ideas in [I. D'Ambrosio, Hexagon 2612.05265v1](https://hexagonmath.org/2612.05265v1). All the lemmas used for this step are proved in the files.
8. **Extraction.** `GridCone`, `GridTrace`, `GridPull`, `WideStep` and `WidePanel` give the transport identities. The chosen seed and the same lifted vectors yield an actual point $X_m$ for every positive integer $m$. Different orders of multiplying by the chosen primes lead to literally the same point in the full space. Reverse transport excludes the exceptional region on the required multiplicative grid. `BoardWorld`, `BoardDecode` and `BoardRead` obtain a partial run and the required final slot from every realization, including realizations in higher dimension.

## Relation to the English manuscript

The formal proof uses a different computation and a different calibration from the low-dimensional realization in [OpenConvexCodes.pdf](OpenConvexCodes.pdf). In particular its positive construction uses six real coordinates and as many prime directions as the one fixed computation requires. This gives a self-contained verification of the question with unrestricted dimension. The complementary non-enumerability result, the dimension-three construction, the arithmetical hierarchy bounds and the results about effectiveness in the paper require their additional arguments. They do not follow simply by reading a dimension bound into `main`.

## Sources

[Chen, Frick and Shiu, Question 4.5](https://arxiv.org/abs/1803.11516) and [Kunin, Lienkaemper and Rosen](https://arxiv.org/abs/2002.03542) give the open question and its context. The positive result for the plane is due to [Bukh and Jeffs](https://arxiv.org/abs/2207.06290). The project and its notes were developed with AI assistance.
