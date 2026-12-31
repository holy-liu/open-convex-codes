# Open convex neural codes and realization spectra

**For every fixed dimension at least three, and with no dimension bound, ordinary recognition is $\Sigma^0_2$-complete and effective recognition is $\Sigma^0_3$-complete under computable many-one reductions.** Each reduction outputs one finite code. An effective realization has one program enumerating rational open balls tagged with the labels of the open convex sets.

## Weighted counts using the two directions of escape

[English paper](Joint/Flank.md) · [Explicit exponents](Joint/FlankBound.lean) · [Realizations](Joint/FlankBudget.lean) · [Counting](Joint/FlankRoutes.lean) · [Geometry](Joint/FlankLift.lean)

Suppose the words contained in each maximal word are closed under intersection. Let $d\le n$ bound the number of distinct membership columns within any word, or simply the maximum number of simultaneously present labels. Put $t=d-\lfloor\log_3(2^d)\rfloor$ and $\varphi=(1+\sqrt5)/2$. The total polygonal cost in either planar model is at most

$$
282000\,n^{10}\,2^d\left\lceil\varphi^t\right\rceil.
$$

For $d=n$ this gives a base of $2.38869728\ldots$ up to polynomial factors. If $250d\le199n$, a bound of $2^{n+o(n)}$ follows. With the selected-comparisons condition and at most $z$ selected columns per word, the cost bound holds with $\left\lceil(5/3)^t(9/5)^z\right\rceil$ in place of the golden-ratio factor. The unrestricted upper base remains three in these estimates.

## Distinct membership columns within one word

[English paper](Joint/Columns.md) · [Main bounds](Joint/ColumnBound.lean) · [Realizations](Joint/ColumnBudget.lean) · [Local geometry](Joint/ColumnGeometry.lean)

For each word $M$, form the membership matrix of all codewords contained in $M$, using only labels in $M$. Let $r$ bound the number of distinct columns of every such matrix. Equal columns may identify different labels in different matrices. The total number of polygonal inequalities needed in either planar model is at most

$$
836\,n^4\,3^r .
$$

With selected comparisons, the local overlap theorem below also holds with $r$ in place of $d$ and with $z$ counting distinct columns contributed by the selected labels within each word. This gives two sufficient conditions for the target rate $2^{n+o(n)}$. The first is $3^r\le2^{n+o(n)}$. The second is $204r+149z\le149(n+o(n))$ with the selected-comparisons hypothesis. The number of columns may equal $n$, so the unrestricted base remains at most three.

## Local overlap and selected comparisons

[English paper](Joint/Reach.md) · [Main bounds](Joint/ReachBound.lean) · [Geometry](Joint/ReachBudget.lean) · [Local counting](Joint/ReachCount.lean)

Let $d$ bound the number of labels present at any point. Choose a set $E$ hitting $A\setminus B$ for every defective ordered pair as defined below. Let $z$ bound the number of these chosen labels in any one word. Both planar models admit an upper bound of

$$
123000\,n^{10}\,2^{d+(d-\lfloor\log_3(2^d)\rfloor)+z}
$$

for $d\le n$. Thus $204d+149z\le149(n+o(n))$ suffices for a bound of $2^{n+o(n)}$. In particular, under local intersection closure one may take $z=0$, and a maximum overlap of $73\%$ of the labels suffices. The general depth estimate of order $3^d$ up to polynomial and word-count terms remains available without these hypotheses.

## Intersections detected on selected labels

[English paper](Joint/Trace.md) · [Rates and selection](Joint/TraceBound.lean) · [Realization theorem](Joint/TraceBudget.lean) · [Counting](Joint/TraceMass.lean)

Call an ordered pair of words $A,B$ defective when they are contained in a common word but $A\cap B$ is missing. Choose $e$ labels meeting $A\setminus B$ for every such pair. The local intersection bound below extends to these codes at a cost of a factor $2^e$. In both planar models, $2^{o(n)}$ words and $e=o(n)$ give an upper bound of $2^{n+o(n)}$ on the total number of inequalities. This includes codes with $o(n)$ defective pairs, under the same word count condition.

## Branching and local intersection closure

[English paper](Joint/Outlet.md) · [Quantitative results](Joint/OutletBound.lean) · [Geometric construction](Joint/OutletModel.lean) · [Support counting](Joint/OutletVolume.lean)

Assume the words contained in each maximal word are closed under intersection. For either planar model in which the code is realizable, the total number of affine inequalities needed is at most

$$
13628\,n^6\,2^{n+(n-\lfloor\log_3(2^n)\rfloor)}.
$$

This gives an exponential base of about 2.58304 up to a polynomial factor. Under the same local hypothesis, $2^{o(n)}$ words suffice for an upper bound of $2^{n+o(n)}$, with no restriction on maximum word size. The unrestricted base-three estimate below still applies without the local hypothesis.

## A base-three bound for both planar models

[English paper](Joint/Restore.md) · [Main theorems](Joint/RestoreBound.lean) · [Perturbation](Joint/RestoreData.lean) · [Counting](Joint/RestoreBands.lean)

A code with $n$ labels, $m$ words and maximum word size $d$ admits the following total budget of affine inequalities in either planar convex model in which it is realizable.

$$
n\big[8+12m+12(2n+4n^2)(2+3^d)\big].
$$

The universal upper bound is $236n^3\,3^n$. If $3^d\le 2^{n+o(n)}$, the total cost is at most $2^{n+o(n)}$. In particular this applies when $100d\le63n$. The argument restores witness orders after counting the preliminary corners, so the number of words enters additively. The universal base-two bound remains open here.

## How local overlap changes the planar bound

[English paper](Joint/Width.md) · [Main theorems](Joint/WidthDepth.lean) · [Local counting](Joint/WidthRows.lean)

Suppose that every word has at most $d$ labels. In either planar convex model the following total budget of affine inequalities suffices whenever the code is realizable in that model.

$$
n\left[8+12(2n+4n^2)(d+1)\right]4^d.
$$

This is cubic for fixed depth. In particular, $2d\le n+o(n)$ gives a uniform $2^{n+o(n)}$ bound. The Lean theorem `Width.half_depth` includes the sublinear error estimate. The universal base-two question remains open.

## Smaller budgets for both planar models

[English paper](Joint/Four.md) · [Combined theorem](Joint/FourBound.lean) · [Counting argument](Joint/FourCount.lean) · [Closed model](Joint/ClosedTotal.lean)

For either planar open or planar closed convex codes, let $S(n)$ be the least universal total budget of strict or weak affine inequalities for bounded polygonal realizations with $n$ labels. The code includes the empty word. Then

$$
2^n\le(2S(n)+1)(2n+1),\qquad S(n)\le34n\,4^n.
$$

The upper bound improves the earlier base-six estimate below. The proof counts an exceptional label and four states per label, using the fact that a word witness can stop an extension only when at most one painted label belongs to that word. The closed construction includes empty sets, points and segments. The optimal exponential base is still open.

## Single exponential size in the plane

[English paper](Joint/Exponential.md) · [Total upper bound](Joint/ExpTotal.lean) · [Two-sided theorem](Joint/ExpSharp.lean) · [Counting argument](Joint/ExpCharge.lean)

For an exact planar open convex code with $n$ labels and $m$ words, including the empty word, bounded polygon interiors suffice with at most

$$
6n+2\cdot3^n(m+2n+4n^2)\le 20\cdot6^n
$$

strict affine inequalities **in total**. For bounded inputs the polygons can be chosen with interiors inside the respective input regions. A presentation using $s$ inequalities has at most $(2s+1)(2n+1)$ words, including boundary words. Since the full code occurs, the worst-case total size is $2^{\Theta(n)}$. The exact base remains open. This improves the [Bukh–Jeffs factorial upper bound for open realizations](https://arxiv.org/pdf/2207.06290#page=2). The formal metric counts inequalities. The paper explains the passage to polygon vertices.

## The planar case

[English paper](Joint/Planar.md) · [Prescribed vertical sections](Joint/SweepSlices.lean) · [Polygonal realization](Joint/SweepPlane.lean) · [Effective witnesses](Joint/PlaneCode.lean) · [Comparison theorems](Joint/PlaneComparison.lean)

**In dimension two, ordinary recognition, effective recognition, spectrum inclusion and spectrum equality are primitive recursive.** A planar spectrum is either empty or full. If the other input may have arbitrary dimension, the direction of inclusion determines whether the comparison is many-one equivalent to effective recognition or ordinary nonrealizability. Equality has the degree of their disjoint sum.

[Bukh and Jeffs](https://doi.org/10.1137/22M1511187) proved planar decidability. Our Lean proof uses vertical interpolation. For bounded families it preserves the exact sections on finitely many prescribed vertical lines and the collection of all vertical codes while shrinking the regions to polygonal subsets. Ordinary recognition also covers unbounded open regions.

## Completeness of spectrum inclusion and equality

[English paper](Joint/SpectrumCompleteness.md) · [Main theorems](Joint/SpectrumCompleteness.lean) · [Fixed targets](Joint/SpectrumBoundary.lean) · [Universal reduction](Joint/SpectrumUniversal.lean)

**Spectrum inclusion and spectrum equality are lightface $\Pi^1_1$-complete** for any two fixed dimensions at least three and for the unrestricted problem. Each comparison stays complete with a fixed right task exactly when its spectrum is nonempty and proper. A single primitive recursive reduction witnesses both lower bounds. It has a primitive recursive inverse on its image even up to incidence equivalence.

The argument adapts [Cole and Simpson's Theorem 5.7](https://sgslogic.net/t20/papers/masshyp.pdf#page=12) to finite open convex codes. The [binary coding lemma](Joint/BinaryEnvelope.lean) and [geometric reduction](Joint/SpectrumReduction.lean) connect separation in Baire space with the finite comparison problems.

[Run the verification](Joint/README.md#full-verification) · [Kernel replay](Joint/ProjectReplay.log) · [Sources and logs](Joint.zip)

## Separating paths from an oracle spectrum

[English proof](Joint/SeparatingPaths.md) · [Finite obstructions](Joint/OracleBarrier.lean) · [Separation theorem](Joint/LimitBranches.lean)

Given a task with no effective realization, we construct an effective $G_\delta$ class of noncomputable oracles outside its spectrum. The class is nonempty exactly when the input tree on natural numbers has a branch. The construction is the separation step in the completeness proof above.

## Upper bounds for oracle spectrum comparison

[English proof](Joint/ComparingSpectra.md) · [Finite tests](Joint/OracleTests.lean) · [Coanalytic bounds](Joint/OracleComparison.lean)

Whether every oracle capable of realizing one finite code can also realize a second is a lightface $\Pi^1_1$ predicate. The same holds for equality of the spectra. Both dimension requirements can be part of the input. The proof builds a primitive recursive tree whose infinite paths witness a failure of inclusion.

## Reversible changes of dimension for every oracle

[English proof](Joint/OracleIsomorphism.md) · [Recovering indices](Joint/DistinctUnion.lean) · [Simultaneous bijections](Joint/SpectrumIso.lean)

For any two fixed dimensions at least three, or with either dimension unrestricted, there is a primitive recursive bijection of finite presentations preserving ordinary and effective realizability and **every oracle answer at once**. The maps compose coherently and have primitive recursive inverses. There is also a version for incidence classes under relabeling and removal of redundant rows and columns.

## Classification of realization spectra

[English proof](Joint/RealizationSpectra.md) · [Classification and uniform transformation](Joint/SpectrumIndex.lean) · [Oracle construction](Joint/BallSchedule.lean)

For any fixed dimension at least three, and also when any dimension is allowed, the possible sets of oracles that can enumerate an open convex realization are **exactly the upward Turing closures of effective $F_\sigma$ subsets of Cantor space**. One primitive recursive transformation converts any dimension and code into an index for such a set, preserving ordinary, effective and all oracle answers. It uses a fixed program obtained by an existence proof. The finite constants used in the oracle search can depend on the original model.

## Rational grids for arbitrary codes and dimensions

[English proof](Joint/RationalGrids.md) · [Finite grid tests](Joint/BallGrid.lean) · [Margins](Joint/BallRounds.lean) · [Binary paths](Joint/BallPrefixes.lean)

A uniform primitive recursive predicate on binary prefixes describes ordinary realizations in a specified dimension. Two natural parameters fix the meshes. Passing all rounds gives the actual open convex sets. In the converse direction a finite set of verified positive observations suffices at each step.

## One exact code for a countable union

[English proof](Joint/CountableUnion.md) · [Program transformation](Joint/ColumnReader.lean) · [Full spectrum](Joint/UnionCompiler.lean) · [Primitive recursion](Joint/PrimitiveUnion.lean)

Given one index for a sequence of uniformly effectively closed sets of binary sequences, a primitive recursive function produces one finite code. For every oracle and in every dimension at least three, relative realizability is equivalent to computing a member of the union. The same output works for ordinary and effective realizations. The full theoretical list is far too large for routine expansion.

## Exact codes for an eventual condition on paths

[English proof](Joint/EvenTail.md) · [Compiled theorem](Joint/EvenCompiler.lean) · [Local mark](Joint/EvenMarks.lean) · [Repeated coordinates](Joint/FiniteCopies.lean)

The input is a program forbidding binary prefixes. Ask for a path that avoids the forbidden prefixes and has only finitely many true even bits. The second condition can discard limit paths. A single executable construction gives the ordinary, effective and relative realization tests in all dimensions for these witnesses. The proof allows arbitrarily late last marks.

## Recovering a tail condition from a single code

[English proof](Joint/MovingTable.md) · [Emission](Joint/MovingImage.lean) · [Local checks](Joint/RoofAtlas.lean) · [Readout](Joint/RoofReadout.lean)

The four parts of the moving table give one list of numeric rows. A local certificate handles even the case of an initial segment with no global solution. In any simultaneous realization of the prefix board, one orbit supplies the oracle path and the tail condition together.

## A moving half-space

[English proof](Joint/MovingRoof.md) · [Saturation](Joint/SweepInsertions.lean) · [Executable cutoff](Joint/RoofCutoff.lean) · [Build instructions](Joint/README.md)

Two orders of eventuality give a finite exterior test for relay boards with only finitely many marked sites. The result needs no known bound on the final marked address. One can preserve an arbitrary finite initial segment and the reachable component while making all exterior readings occur together at any sufficiently large height.

## Reversible changes of dimension

[English proof](Joint/Isomorphism.md) · [Coherent maps](Joint/CoherentRecognition.lean) · [Quotient isomorphisms](Joint/RecognitionIso.lean) · [Build instructions](Joint/README.md)

A single primitive recursive function implements bijections between the recognition problems in any fixed dimensions at least three and the unrestricted problem. Each bijection preserves ordinary and effective recognition together. The inverse swaps the parameters. The maps compose exactly, both on literal lists and on the quotient by incidence equivalence. The result concerns existence of reversible changes of input, with fixed choices inherited from the ordinary reduction.

## Primitive recursive embeddings for both recognition problems

[English proof](Joint/PrimitivePair.md) · [Strict growth after reduction](Joint/PrimitivePair.lean) · [Dimension as input](Joint/RecognitionMode.lean) · [Build instructions](Joint/README.md)

Every pair $B\subseteq A$ with $A\in\Sigma^0_2$ and $B\in\Sigma^0_3$ is represented by a primitive recursive family of exact tables. In every dimension at least three the ordinary answer is $A$ and the effective answer is $B$. The reduced widths increase strictly. The range up to incidence equivalence and a decoder are primitive recursive. The proof uses existential choices of fixed data for the ordinary component.

## A recognizable family with complete effective recognition

[English proof](Joint/GeometricFamily.md) · [Pair classification](Joint/PairClassification.lean) · [Geometric family](Joint/GeometricFamily.lean) · [Run and verify](Joint/README.md)

One fixed primitive recursively recognizable family consists entirely of ordinarily realizable codes in dimension three. Within the family, effective recognition is $\Sigma^0_3$-complete and lack of an effective realization is $\Pi^0_3$-complete. This holds for every fixed dimension at least three and without a dimension bound. The reductions are primitive recursive, with inequivalent outputs on distinct inputs.

On the larger family of outputs of the recoverable compiler, a computable map can represent the ordinary and effective answers $A,B$ simultaneously exactly when $A$ is co-c.e., $B$ is $\Sigma^0_3$ and $B\subseteq A$. The [unrestricted classification](RealDecision/PairedRecognition.lean) allows general $\Sigma^0_2$ ordinary answers.

## An executable compiler with a recoverable variant

[Generation theorem](Joint/Generation.md) · [Primitive recursion](Joint/Primitive.md) · [Row and column estimates](Joint/SlotWindow.md) · [Recovery after relabeling](Joint/Recovery.md) · [Run and verify](Joint/README.md) · [Archive](Joint.zip)

Given an index enumerating forbidden binary prefixes by halting, [the compiler](Joint/ExecutableBoard.lean) returns **one finite exact code**. Its ordinary, effective and oracle-relative realization predicates recover nonemptiness, a computable path and a path computable from the oracle, respectively, in every dimension at least three. Lower dimensions are excluded. The [primitive recursive specification](Joint/PrimitiveCompiler.lean) includes the empty input class and the forced geometry for nonempty classes.

[Changing the padding](Joint/RecoverableCompiler.lean) makes the number of distinct columns strictly increasing in the input index. This gives a primitive recursive inverse even after relabeling or repeating rows and columns. [Membership in this family](Joint/OrbitRecognition.lean) up to that equivalence is primitive recursive. Both distinct row and column counts have quadratic order in the integer index. The constants are extremely large. The recorded examples exercise finite stages and certified shortcuts. No complete general-case table has been materialized.

## Uniform separation of presentations

[English proof](Joint/UniformSeparation.md) · [Uniform theorem](Joint/UniversalGrowth.lean) · [Counting argument](Joint/UniformEscape.lean)

One primitive recursive function of a procedure index, a live path index and a position gives a sequence of presentations with exactly the same allowed words. Across distinct positions all possible answers are inequivalent under relabeling after reducing duplicate columns. At most $2(k+1)2^{2^k}$ positions admit an answer with at most $k$ distinct columns or at most $k$ nonempty words. This holds even for enumerable output relations with many answers, provided they are total and correct on the nonempty inputs for the single effective realization question in dimension three.

## Index dependence and nine path classes

[Size lower bound](Joint/PresentationCost.md) · [Classification](Joint/FiniteProfiles.md) · [Lean proofs and verification](Joint/README.md)

For each fixed nonempty class, even fixing the predicate on **every finite word**, a uniform computable reduction must sometimes use arbitrarily many distinct labels after removing duplicate incidence columns. This already holds if it only tests existence of a computable path via effective realizability in dimension three. A separate classification gives exactly nine path sets for programs with the outer constructor `prec` in the specified encoding.

## Joint exterior certificates and a fixed machine

[English proof](Joint/Joint.md) · [Lean guide](Joint/README.md) · [Exact exterior](Joint/EffectiveExterior.lean) · [Concrete output theorem](Joint/ExplicitSpectrum.lean) · [Archive](Joint.zip) · [SHA-256](Joint.zip.sha256)

A relay board permits a finite test of all exterior words. One extension realizes all the accepted words while keeping any prescribed finite prefix. The [uniform spectrum theorem for this board](Joint/RawSpectrum.lean) works for every input, including an empty class. The release also gives an explicit path machine and [executable real tests](Joint/ArithmeticTests.lean). The [executable assembly](Joint/ExactGeneration.lean) supplies the calibrated chart, stability proof and faithful printout required by the incidence-list theorem.

## Stopping times and recoding

[Research note](Stopping/Stopping.md) · [Eight Lean modules and a finite prefix demo](Stopping/README.md) · [Archive](Stopping.zip) · [SHA-256](Stopping.zip.sha256)

A fixed refinement of the observation device can encode halting in the final exterior table even when every input presents the same nonempty closed class. A second refinement can detect whether a specified infinite sequence is excluded. These obstructions concern the prescribed images of those devices. They leave room for a different construction that preserves the same oracle spectrum. [Interleaved](Stopping/Interleaved.lean) gives a uniform recoding that avoids a uniformly computable list of sequences.

## Finite observations and a runnable generator

[Research note](Generator/Extraction.md) · [Run instructions](Generator/README.md) · [Standalone Lean program](Generator/Neural.lean) · [Verification](Generator/RuntimeProof.lean) · [Examples](Generator/examples.json) · [Download](Generator.zip) · [SHA-256](Generator.zip.sha256)

The generator gives an exact code for a binary safety automaton. For an arbitrary program it can certify emptiness at a finite stage. A surviving stage is inconclusive. The [counterexample](Generator/StageSearch.lean) shows why this approximation can miss the oracle spectrum.

The [local certificate](Generator/LocalCertificate.lean) and [exterior test](Generator/ExteriorCertificate.lean) allow every inactive row to be blank. The [increasing-table theorem](Generator/IncreasingTables.lean) bounds the number of strict updates by the number of possible compressed exterior words. It leaves the last update time unknown. The [threshold obstruction](Generator/RowBarrier.lean) concerns the abstract observation problem. This stage left the final table for its fixed device undetermined. The [joint exterior construction](Joint/Joint.md) uses a different board to obtain an unrestricted selector.

## A uniform index theorem

[Third paper](UniformSpectrum/Uniformity.md) · [Six additional Lean modules](UniformSpectrum/README.md) · [Statement and axiom audit](UniformSpectrum/ReviewUniform.log) · [Complete archive](UniformSpectrum.zip) · [SHA-256](UniformSpectrum.zip.sha256)

[One total computable function](UniformSpectrum/UniformSpectrum.lean) takes any index for a list of forbidden binary prefixes to a single exact finite neural code. For every oracle and every dimension at least three, the oracle can present a realization exactly when it computes an infinite sequence avoiding all forbidden prefixes. An empty class produces a code with no ordinary realization in any dimension.

[Comparison and size](UniformSpectrum/SpectrumOrder.lean) proves that the construction preserves and reflects Muchnik reducibility. Even on indices forbidding no strings, any selector satisfying the weaker computable-oracle specification on nonempty classes must use unboundedly many labels. The existence proof fixes a background, a finite exterior table and a padding constant. The subsequent [compiler](Joint/Generation.md) computes these data on a relay board.

## Recognition and individual spectra

[Recognition paper](RealDecision/Recognition.md) · [Realization spectra paper](RealDecision/PathSpectra.md) · [Lean proofs and reproduction instructions](RealDecision/README.md) · [Download](RealDecision.zip) · [SHA-256](RealDecision.zip.sha256)

The [definitions](RealDecision/RecognitionTypes.lean) and [main theorems](RealDecision/MainTheorems.lean) give the two classifications. The [simultaneous theorem](RealDecision/PairedRecognition.lean) characterizes which pairs of predicates one computable map can encode. The new [arithmetic, evaluation and extraction proofs](RealDecision/ConvexRecognition.lean) discharge all three assumptions of the Arithmetic release.

[The spectrum theorem](RealDecision/PathSpectrum.lean) associates one finite code to each nonempty effectively closed class of binary sequences. In every dimension at least three, an oracle can present a realization precisely when it computes a member of the class. The uniform construction above resolves the remaining index question.

The release adds 132 Lean proof modules. The [joint audit](RealDecision/ReviewComplete.log) displays the statements and axiom reports for 15 results. The two English manuscripts are research drafts. The original LeftToSolve decision problem and the additional local checks are documented [separately](Submission.md).

A point gives a word by listing all the sets that contain it. A realization must produce exactly the prescribed words. We include the empty word in every input. The known decidability result in the plane is due to [Bukh and Jeffs](https://arxiv.org/abs/2207.06290).

## Previous release · Arithmetic programs and normalized readings

[English proof note](Arithmetic/Arithmetic.md) · [Nine Lean modules](Arithmetic/README.md) · [Exact statements](Arithmetic/ReviewArithmetic.log) · [Download](Arithmetic.zip)

Both recognition problems now share a single arithmetic test. The [compiler](Arithmetic/WordCompiler.lean) translates membership of an entire word into unbounded acceptance by a four-input program. The [finite observation theorem](Arithmetic/FiniteSigns.lean) gives arbitrary precision from finitely many sign constraints without a prior bound on the normalized coefficients.

Both many-one classifications were conditional at this stage. The [ordinary theorem](Arithmetic/ArithmeticBridge.lean) needs decidability of the arithmetic test. The [effective theorem](Arithmetic/NormalizedRead.lean) also needs projective curve evaluation and extraction of the normalized coefficients over one common field. See the [earlier proof boundary](Arithmetic/Arithmetic.md#6-formal-boundary).

## One exact code per input

[English proof draft](OneCode/OneCode.md) · [Nine Lean modules](OneCode/README.md) · [Theorem statements and axioms](OneCode/ReviewOne.log) · [Download the package](OneCode.zip)

The draft proposes computable many-one completeness at $\Sigma^0_2$ for ordinary recognition and at $\Sigma^0_3$ for recognition by computably enumerable open sets, in every fixed dimension at least three and in unrestricted dimension.

The Lean development selects a single joint word set, reduces membership to bounded tests and real quantifiers, and proves that seven pairs of sign labels determine a common scale under calibration. The full many-one classifications were still conditional in that version. At that stage the [remaining arguments](OneCode/OneCode.md#9-audit-boundary) concerned rational choices, the decision procedure for real formulas and computability of the geometric constructions. For the exact hypotheses see [ExactRequest.single](OneCode/ExactRequest.lean) and [DenseOrbit.conditional](OneCode/DenseOrbit.lean).

## One label with a universal boundary trace

[English proof](UniversalTrace/UniversalTrace.md) · [Lean theorem](UniversalTrace/GeometricTracks.lean) · [Hierarchy results](UniversalTrace/HierarchyResults.md) · [Reproduction](UniversalTrace/README.md) · [Download](UniversalTrace.zip)

There is a finite exact code realizable in dimension three with a distinguished label. In **every** finite-dimensional realization, a quadratic projective curve approaches the boundary of that label. One sequence of samples along the curve separates every disjoint pair of computably enumerable sets by restricting to an arithmetic progression of sample indices. The label and the geometric sampling ratio are fixed in advance. The curve can depend on the realization.

This statement concerns a single code. The many-one reduction in the boundary-trace package targets finite templates, where some words are compulsory and others are optional. The [new release](RealDecision/README.md) supplies the reduction to one exact code per input. For realizations by computably enumerable open sets the package proves the $\Sigma^0_3$ upper bound. The matching completeness theorem concerns effective runs on a fixed board.

## Earlier classification by disjunctive truth-table reductions

[Read the proof](ThreeHierarchy/ProofGuide.md) · [Inspect the statements](ThreeHierarchy/Statements.lean) · [Check the seven modules](ThreeHierarchy/README.md) · [Download the proof package](ThreeHierarchy.zip)

For every predicate of the form $\exists a\,\forall b\,R(e,a,b)$ with computable $R$, a primitive recursive function produces a finite list of codes from $e$. On a true input, at least one code on that list has a three-dimensional realization. On a false input, every code on the list fails in every finite dimension. A single computable test supplies the matching upper bound uniformly in the dimension. The list may have more than one member.

| Result | Lean declaration in `OpenConvexCodes` |
| --- | --- |
| Undecidability in dimension three | `three_undecidable` |
| Neither side is computably enumerable for fixed $d \ge 3$ | `neither_enumerable` |
| Uniform upper bound and finite-list reduction | `uniform_upper`, `uniform_lower` |
| Completeness for fixed dimensions and unrestricted dimension | `classification`, `three`, `unrestricted` |

All seven modules compiled under Lean 4.33.1 and passed separate kernel replay relative to their imports. The [verification record](ThreeHierarchy/Verification.md) includes the [axiom report](ThreeHierarchy/Statements.log) and [checksums](ThreeHierarchy/SHA256SUMS). Use the build instructions **inside** [ThreeHierarchy](ThreeHierarchy/README.md). The development includes an adaptation of [Math_XMUM's simplex fixed-point theorem](https://github.com/math-xmum/Brouwer/tree/0733484a2d5abc562d22dadd403e8a9006730448) under its [MIT license](ThreeHierarchy/third-party/Brouwer-LICENSE).

## Earlier proof of unrestricted undecidability

Left to Solve merged [PR #390359](https://github.com/lefttosolve2/open-math-agents/pull/390359) for the unrestricted decision problem. Its checker verdict applies to the [single submitted file](Submission.md). The seven-module extension above was checked separately in a local Lean installation.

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

The [23-page manuscript](OpenConvexCodes.pdf) uses a different calibration and computation. The newer Lean development establishes the fixed-dimension undecidability and non-enumerability claims and the disjunctive classification. The [new Lean proofs](RealDecision/README.md) use a separate construction for the many-one classifications. Claims specific to the original manuscript should be evaluated separately.

See the [manuscript notes](Manuscript.md) for the proposed stronger results, reproduction instructions for the finite tests, and a page-by-page guide. [Markdown](Undecidability.md) and [Typst](OpenConvexCodes.typ) sources are provided.

## Context and credit

Published by [holy-liu](https://github.com/holy-liu) with substantial AI assistance from OpenAI Codex. This work is offered for independent scrutiny. Historical priority and peer review remain separate questions.

- [Chen, Frick and Shiu, Question 4.5](https://arxiv.org/abs/1803.11516) and [Kunin, Lienkaemper and Rosen](https://arxiv.org/abs/2002.03542) give the motivating problem and background.
- [Bukh and Jeffs](https://arxiv.org/abs/2207.06290) establish decidability in the plane.
- [I. D'Ambrosio, Hexagon 2612.05265v1](https://hexagonmath.org/2612.05265v1) supplies the starting ideas for the pencil, calibration and projection arguments.
- The formal input definitions in the standalone and modular versions reproduce the content of the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/9f94bbb6cadacd6d0ab98b96b077c74b5385dde9/statements/neural-code-convexity-decidable.lean) with formatting changes and a negative conclusion. See the original [notice](third-party/NOTICE) and [Apache 2.0 license](third-party/LICENSE) for the upstream material.
