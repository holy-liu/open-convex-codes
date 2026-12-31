# One exact open convex code from a forbidden-prefix program

[Generation](Generation.md) · [Primitive recursion](Primitive.md) · [Sizes](SlotWindow.md) · [Recovery](Recovery.md) · [Self-reference and growth](UniformSeparation.md)

The input $j$ is a natural number decoded by Mathlib as a partial recursive program. It forbids a finite binary list when it halts on its encoding, including the empty list. Let $P_j$ be the set of infinite binary sequences avoiding these forbidden prefixes.

[ExactCompiler.generate](ExecutableBoard.lean) outputs a natural label count $m$ and a list of rows of labels in $0,\ldots,m-1$. The empty word is always implicit. The code consists of exactly the indicated subsets and that empty word. One table works in **all** dimensions and for **all** oracles.

| Type of open convex realization in dimension $d$ | Necessary and sufficient condition |
|---|---|
| Ordinary | $d\ge3$ and $P_j$ has a member |
| Effective by enumeration of rational open balls | $d\ge3$ and $P_j$ has a computable member |
| Relative to $Y$ | $d\ge3$ and $Y$ computes a member of $P_j$ |

The theorem also forces fragmented atoms and nonsemianalytic crossings in realizations of the general output. [A second compiler](RecoverableCompiler.lean) normalizes the rows and columns and makes the input recoverable even after relabeling.

## Weighted counts using the two directions of escape

[English paper](Flank.md) · [Explicit exponents](FlankBound.lean) · [Realizations](FlankBudget.lean) · [Counting](FlankRoutes.lean) · [Geometry](FlankLift.lean)

Suppose the words contained in each maximal word are closed under intersection. Let $d\le n$ bound the number of distinct membership columns within any word, or simply the maximum number of simultaneously present labels. Put $t=d-\lfloor\log_3(2^d)\rfloor$ and $\varphi=(1+\sqrt5)/2$. The total polygonal cost in either planar model is at most

$$
282000\,n^{10}\,2^d\left\lceil\varphi^t\right\rceil.
$$

For $d=n$ this gives a base of $2.38869728\ldots$ up to polynomial factors. If $250d\le199n$, a bound of $2^{n+o(n)}$ follows. With the selected-comparisons condition and at most $z$ selected columns per word, the cost bound holds with $\left\lceil(5/3)^t(9/5)^z\right\rceil$ in place of the golden-ratio factor. The unrestricted upper base remains three in these estimates.

## Distinct membership columns within one word

[English paper](Columns.md) · [Main bounds](ColumnBound.lean) · [Realizations](ColumnBudget.lean) · [Local geometry](ColumnGeometry.lean)

For each word $M$, form the membership matrix of all codewords contained in $M$, using only labels in $M$. Let $r$ bound the number of distinct columns of every such matrix. Equal columns may identify different labels in different matrices. The total number of polygonal inequalities needed in either planar model is at most

$$
836\,n^4\,3^r .
$$

With selected comparisons, the local overlap theorem below also holds with $r$ in place of $d$ and with $z$ counting distinct columns contributed by the selected labels within each word. This gives two sufficient conditions for the target rate $2^{n+o(n)}$. The first is $3^r\le2^{n+o(n)}$. The second is $204r+149z\le149(n+o(n))$ with the selected-comparisons hypothesis. The number of columns may equal $n$, so the unrestricted base remains at most three.

## Local overlap and selected comparisons

[English paper](Reach.md) · [Main bounds](ReachBound.lean) · [Geometry](ReachBudget.lean) · [Local counting](ReachCount.lean)

Let $d$ bound the number of labels present at any point. Choose a set $E$ hitting $A\setminus B$ for every defective ordered pair as defined below. Let $z$ bound the number of these chosen labels in any one word. Both planar models admit an upper bound of

$$
123000\,n^{10}\,2^{d+(d-\lfloor\log_3(2^d)\rfloor)+z}
$$

for $d\le n$. Thus $204d+149z\le149(n+o(n))$ suffices for a bound of $2^{n+o(n)}$. In particular, under local intersection closure one may take $z=0$, and a maximum overlap of $73\%$ of the labels suffices. The general depth estimate of order $3^d$ up to polynomial and word-count terms remains available without these hypotheses.

## Intersections detected on selected labels

[English paper](Trace.md) · [Rates and selection](TraceBound.lean) · [Realization theorem](TraceBudget.lean) · [Counting](TraceMass.lean)

Call an ordered pair of words $A,B$ defective when they are contained in a common word but $A\cap B$ is missing. Choose $e$ labels meeting $A\setminus B$ for every such pair. The local intersection bound below extends to these codes at a cost of a factor $2^e$. In both planar models, $2^{o(n)}$ words and $e=o(n)$ give an upper bound of $2^{n+o(n)}$ on the total number of inequalities. This includes codes with $o(n)$ defective pairs, under the same word count condition.

## Branching and local intersection closure

[English paper](Outlet.md) · [Quantitative results](OutletBound.lean) · [Geometric construction](OutletModel.lean) · [Support counting](OutletVolume.lean)

Assume the words contained in each maximal word are closed under intersection. For either planar model in which the code is realizable, the total number of affine inequalities needed is at most

$$
13628\,n^6\,2^{n+(n-\lfloor\log_3(2^n)\rfloor)}.
$$

This gives an exponential base of about 2.58304 up to a polynomial factor. Under the same local hypothesis, $2^{o(n)}$ words suffice for an upper bound of $2^{n+o(n)}$, with no restriction on maximum word size. The unrestricted base-three estimate below still applies without the local hypothesis.

## A base-three bound for both planar models

[English paper](Restore.md) · [Main theorems](RestoreBound.lean) · [Perturbation](RestoreData.lean) · [Counting](RestoreBands.lean)

A code with $n$ labels, $m$ words and maximum word size $d$ admits the following total budget of affine inequalities in either planar convex model in which it is realizable.

$$
n\big[8+12m+12(2n+4n^2)(2+3^d)\big].
$$

The universal upper bound is $236n^3\,3^n$. If $3^d\le 2^{n+o(n)}$, the total cost is at most $2^{n+o(n)}$. In particular this applies when $100d\le63n$. The argument restores witness orders after counting the preliminary corners, so the number of words enters additively. The universal base-two bound remains open here.

## How local overlap changes the planar bound

[English paper](Width.md) · [Main theorems](WidthDepth.lean) · [Local counting](WidthRows.lean)

Suppose that every word has at most $d$ labels. In either planar convex model the following total budget of affine inequalities suffices whenever the code is realizable in that model.

$$
n\left[8+12(2n+4n^2)(d+1)\right]4^d.
$$

This is cubic for fixed depth. In particular, $2d\le n+o(n)$ gives a uniform $2^{n+o(n)}$ bound. The Lean theorem `Width.half_depth` includes the sublinear error estimate. The universal base-two question remains open.

## Smaller budgets for both planar models

[English paper](Four.md) · [Combined theorem](FourBound.lean) · [Counting argument](FourCount.lean) · [Closed model](ClosedTotal.lean)

For either planar open or planar closed convex codes, let $S(n)$ be the least universal total budget of strict or weak affine inequalities for bounded polygonal realizations with $n$ labels. The code includes the empty word. Then

$$
2^n\le(2S(n)+1)(2n+1),\qquad S(n)\le34n\,4^n.
$$

The upper bound improves the earlier base-six estimate below. The proof counts an exceptional label and four states per label, using the fact that a word witness can stop an extension only when at most one painted label belongs to that word. The closed construction includes empty sets, points and segments. The optimal exponential base is still open.

## Single exponential size in the plane

[English paper](Exponential.md) · [Total upper bound](ExpTotal.lean) · [Two-sided theorem](ExpSharp.lean) · [Counting argument](ExpCharge.lean)

For an exact planar open convex code with $n$ labels and $m$ words, including the empty word, bounded polygon interiors suffice with at most

$$
6n+2\cdot3^n(m+2n+4n^2)\le 20\cdot6^n
$$

strict affine inequalities **in total**. For bounded inputs the polygons can be chosen with interiors inside the respective input regions. A presentation using $s$ inequalities has at most $(2s+1)(2n+1)$ words, including boundary words. Since the full code occurs, the worst-case total size is $2^{\Theta(n)}$. The exact base remains open. This improves the [Bukh–Jeffs factorial upper bound for open realizations](https://arxiv.org/pdf/2207.06290#page=2). The formal metric counts inequalities. The paper explains the passage to polygon vertices.

## The planar case

[English paper](Planar.md) · [Prescribed vertical sections](SweepSlices.lean) · [Polygonal realization](SweepPlane.lean) · [Effective witnesses](PlaneCode.lean) · [Comparison theorems](PlaneComparison.lean)

**In dimension two, ordinary recognition, effective recognition, spectrum inclusion and spectrum equality are primitive recursive.** A planar spectrum is either empty or full. If the other input may have arbitrary dimension, the direction of inclusion determines whether the comparison is many-one equivalent to effective recognition or ordinary nonrealizability. Equality has the degree of their disjoint sum.

[Bukh and Jeffs](https://doi.org/10.1137/22M1511187) proved planar decidability. Our Lean proof uses vertical interpolation. For bounded families it preserves the exact sections on finitely many prescribed vertical lines and the collection of all vertical codes while shrinking the regions to polygonal subsets. Ordinary recognition also covers unbounded open regions.

## Completeness of spectrum inclusion and equality

[English paper](SpectrumCompleteness.md) · [Main theorems](SpectrumCompleteness.lean) · [Fixed targets](SpectrumBoundary.lean) · [Universal reduction](SpectrumUniversal.lean)

**Spectrum inclusion and spectrum equality are lightface $\Pi^1_1$-complete** for any two fixed dimensions at least three and for the unrestricted problem. Each comparison stays complete with a fixed right task exactly when its spectrum is nonempty and proper. A single primitive recursive reduction witnesses both lower bounds. It has a primitive recursive inverse on its image even up to incidence equivalence.

The argument adapts [Cole and Simpson's Theorem 5.7](https://sgslogic.net/t20/papers/masshyp.pdf#page=12) to finite open convex codes. The [binary coding lemma](BinaryEnvelope.lean) and [geometric reduction](SpectrumReduction.lean) connect separation in Baire space with the finite comparison problems.

## Separating paths from a spectrum

[Effective separation in Baire space](SeparatingPaths.md) constructs an effective $G_\delta$ class outside the spectrum of a task with no effective realization. Its members are noncomputable and its nonemptiness is equivalent to the existence of a branch passing a given primitive recursive test. [The separation theorem](LimitBranches.lean) is an intermediate result toward a lower bound for comparing finite codes.

## Comparing two oracle spectra

[Comparison by well-founded trees](ComparingSpectra.md) proves lightface $\Pi^1_1$ upper bounds for both spectrum inclusion and spectrum equality, uniformly in the two finite inputs and their dimension requirements. The proof uses a finite conflict check on candidate oracle programs and a single Baire sequence to encode the separation of two spectra. See [the comparison theorems](OracleComparison.lean).

## One bijection for every oracle

[Oracle isomorphisms](OracleIsomorphism.md) gives a common primitive recursive bijection between the recognition problems in any two dimensions at least three, including the unrestricted problem. A single map preserves the entire oracle spectrum as well as the ordinary and effective answers. The same construction works on incidence classes and between the two presentation conventions. See [the column count](DistinctUnion.lean) and [the isomorphism theorem](SpectrumIso.lean).

## Classification of realization spectra

[Which oracles can realize a finite code?](RealizationSpectra.md) For any fixed dimension at least three, and also with the dimension unrestricted, the spectra are exactly the upward Turing closures of effective $F_\sigma$ subsets of Cantor space. The uniform upper bound includes dimensions zero through two. See [the classification](SpectrumIndex.lean), [the oracle search](BallSchedule.lean) and [enumerations of inner balls](BallEnumeration.lean).

## Rational grids for arbitrary inputs

[The grid criterion](RationalGrids.md) works in either direction for an arbitrary input code and dimension. A primitive recursive test on finite bit strings characterizes ordinary realizability by the existence of two natural numbers and a path. The two geometric checks propagate positive marks forward, and a third check retains exact witnesses by compactness. See [the finite predicate](BallPrefixes.lean) and [the margin argument](BallRounds.lean).

## Effective countable unions

[UnionCompiler.generate](UnionCompiler.lean) takes the number of one program on pairs consisting of a column and an encoded prefix. It gives **one** exact code for the union of all the indicated effectively closed classes. Ordinary, effective and relative models in dimensions at least three correspond respectively to a path in some column, a computable path in some column and an oracle-computable path in some column. [English proof](CountableUnion.md) · [Primitive recursion of the ordered output](PrimitiveUnion.lean)

## Paths with finitely many true even bits

A second path condition permits a nonclosed set of witnesses. [EvenCompiler.generate](EvenCompiler.lean) has the same three equivalences as the first compiler with the additional demand that $f(2n)=0$ for all sufficiently large $n$. [The proof](EvenTail.md) uses one [local mark](EvenMarks.lean) and a [bound on repeated coordinates](FiniteCopies.lean). The finite output does not require a bound on the last true even bit.

## Output with a tail condition

The [moving table](MovingTable.md) has an [executable list of numeric rows](MovingImage.lean). A legal finite segment and an unrelated eventually clean board give the [local certificates](RoofAtlas.lean) even when the segment cannot be extended. In a realization, [one orbit](RoofReadout.lean) supplies both the relative path and the eventual absence of marked tiles.

## A moving half-space

For a relay board with only finitely many marked sites, the exterior need not stabilize uniformly in both height and distance. [Two orders of eventuality](MovingRoof.md) give one exact exterior table for all sufficiently large heights, allowing the inserted finite sheets to depend on height. The test has a [computable spatial cutoff](RoofCutoff.lean) independent of the last marked address.

## Reversible changes of dimension

One [primitive recursive isomorphism scheme](Isomorphism.md) carries both answers between any two recognition problems in dimensions at least three or with no dimension bound. It works on literal inputs, on incidence classes, and between the two conventions. Reversing the parameters computes the inverse. See [the uniform map](CoherentRecognition.lean) and [the quotient equivalences](RecognitionIso.lean).

## Simultaneous recognition in arbitrary tables

The [primitive recursive pair theorem](PrimitivePair.md) characterizes all possible answer pairs on unrestricted tables by $\Sigma^0_2$ ordinary and $\Sigma^0_3$ effective predicates with the latter contained in the former. The outputs have strictly increasing reduced width and a primitive recursive decoder on equivalent presentations. [Dimension as an input](RecognitionMode.lean) gives one expanding embedding for the two questions across all source dimensions.

## Recognition within the output family

The [pair classification](GeometricFamily.md) describes exactly which ordinary and effective answers can be encoded inside the outputs of the recoverable compiler, including equivalent presentations. It also gives a single primitive recursively recognizable subfamily whose members all admit ordinary realizations. Effective recognition is still $\Sigma^0_3$-complete on this subfamily, simultaneously in every dimension at least three. See [IncreasingIndices](IncreasingIndices.lean), [PairClassification](PairClassification.lean) and [GeometricFamily](GeometricFamily.lean).

## Start with a finite example

The [recorded preview](QuickCode.log) is JSON Lines. Run `python check_examples.py` to check its six outputs and the shared full-interface cases against their saved values. This check uses Python's standard library. To build just the preview from sources, work in this directory with Lean 4.33.1 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml).

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py --quick --keep
lake env lean -j1 --run QuickCode.lean 9369769 4
```

The final command returns all fifteen proper subsets of four labels for a program defining the complement of the cylinder $[00]$. The same program at budget zero gives `null`. A null result means the search is inconclusive. The [finite classification](FiniteProfiles.md) explains why the shortcut is sound and how nine path sets arise for one syntactic family of programs. The quick build checks the three modules supporting the preview and compares its demo output. It skips the full geometric theorem.

## Running the full interface

After a **full** build with `--keep` the following commands use only bounded tests or certified small branches.

```sh
lake env lean -j1 --run FullCode.lean demo
lake env lean -j1 --run FullCode.lean try 9369769 4
```

| Interface | What happens when the short search fails | Guarantee on a returned table |
|---|---|---|
| [QuickCode](QuickCode.lean) or `FullCode try` | Returns `null` | All three realization spectra |
| `expand-spectrum PROGRAM BUDGET` | Calls the general compiler | All three spectra |
| `expand-strong PROGRAM BUDGET` | Calls the general compiler unless emptiness was certified | Full specification including the geometric clause |
| `expand-general PROGRAM` | Uses the full compiler unconditionally | Full specification |

**Resource warning.** The expand modes can exceed any practical time and memory budget. The [numerical probes](ProbeBoard.log) already give a label count with floor base-two logarithm 943 at the diagnostic row 4. This row has no padding guarantee. Only the small cases and components in the logs have been executed. The theorem concerns totality in unbounded finite computation. The IO layer, JSON formatting and runtime resources are outside the kernel proof.

## Proof map

| Question | Where to look |
|---|---|
| Why does the exterior search stop? | [Geometric proof](Joint.md), [finite ray criterion](RayDecision.lean), [simultaneous insertion](EffectiveExterior.lean) |
| Where is the fixed machine? | [Pins](PrefixPorts.lean), [axes](ExplicitAxes.lean), [path extraction](PrefixBridge.lean) |
| How are the real tests executed? | [Projection](ExecutableProjection.lean), [ray decision](ExecutableRay.lean), [terms](ArithmeticTerms.lean), [tests](ArithmeticTests.lean) |
| Which code is printed? | [Calibration](ConcreteCalibration.lean), [joint answers](JointPatterns.lean), [renderer](NumericalBoard.lean), [full correctness](ExactGeneration.lean) |
| Is this particular ordered list primitive recursive? | [Variable tests](BoundedField.lean), [ordered enumeration](PrimitiveRows.lean), [pruning](PrimitiveScan.lean), [main theorem](PrimitiveCompiler.lean), [variants](PrimitiveInterfaces.lean) |
| Can normalization uniformly control output size? | [Presentation cost](PresentationCost.md), [uniform separation](UniformSeparation.md), [prescribed growth](PrescribedGrowth.lean) |
| How large are the distinct row and column sets? | [Short windows](SlotWindow.lean), [identity blocks](IdentityBlock.lean), [growth with bounded loss](SlotGrowth.lean) |
| Can we recognize a compiler output after renaming? | [Recoverable variant](RecoverableCompiler.lean), [invariant recognition](OrbitRecognition.lean) |

## Full verification

This snapshot contains 274 proof modules in this directory, their compilation and kernel replay logs, and 1223 axiom reports. The incremental checks used `lean -j1 -DwarningAsError=true` and `leanchecker --verbose` on each module. The printed dependencies are all subsets of `propext`, `Classical.choice` and `Quot.sound`. [RayCore](RayCore.lean) contains definitions, with the correctness statements in [RayReport](RayReport.lean).

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py --project-replay --keep
```

The first command checks hashes, saved diagnostics and example outputs, validates the nested archives, and constructs the build plan. It does no theorem checking. The last command compiles the required 446 modules from sources in a temporary directory, one at a time. It replays all 274 proof modules from this directory, reruns five demos, and compares their outputs. Add `--replay-base` to replay the dependency modules as well. The `--project-replay` flag performs an additional sequential kernel replay of all 446 modules. The optional `--keep` saves object files to the local Lake library. Allow substantial time, memory and disk space.

The [combined log](ProjectReplay.log) records 12,879 safe entries from a sequential replay of the incremental objects. The [driver](ReplayProject.lean) begins with Mathlib and `Std.Data.HashSet.Lemmas`, rejects project axioms and direct placeholder references, then replays project declarations in dependency order. It lists 48 compiler-generated `._unsafe_rec` helpers separately. They are excluded from the safe count. The driver uses Lean metaprogramming and is separate from the proof modules. The saved replay and the individual checks are distinct from a clean source rebuild.

[Mathlib](lakefile.toml) is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. [Generator.zip](Generator.zip) embeds the earlier uniform spectrum archive with the underlying geometry, computability proofs and third-party notices. The verifier checks both archive digests. The logs record the original per-module checks. The three-module preview was additionally built from a clean extraction of the initial compiler archive at commit `73a112e`. The broader clean build is separate from the saved incremental logs.

These are research drafts. Lean verifies the formal statements relative to their definitions. The checks do not establish priority or peer review.
