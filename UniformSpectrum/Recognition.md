# Exact recognition of open convex neural codes

> Earlier manuscript. See the [uniform index theorem](Uniformity.md) for the resolution of the uniformity question. Links to the joint audit have been updated.


**Research draft prepared for Zhipeng Liu · Developed with OpenAI Codex · December 2026**

## Abstract

We study finite lists of exact incidence patterns of open convex sets. In each fixed dimension at least three, ordinary realizability is $\Sigma^0_2$-complete under computable many-one reductions. Realizability by computably enumerable open convex sets is $\Sigma^0_3$-complete. Both classifications persist when one may choose any finite dimension. A stronger joint theorem characterizes the pairs of predicates that a single output code can encode. A [companion proof](PathSpectra.md) shows that individual codes can impose the information requirements of arbitrary nonempty effectively closed classes of binary sequences.

This paper gives the new arguments and the precise interfaces to the geometric construction. The [geometric appendix](OneCode.md) and [arithmetic appendix](Arithmetic.md) give the underlying reduction in detail. The Lean sources accompanying these texts are the full proofs. The appendix status notes describe earlier stages of the formalization.

## 1. The two problems

Let $p=(l,L)$ where $l$ is a natural number and $L$ is a finite list of finite lists of naturals. Interpret each list as the subset of $\{0,\ldots,l-1\}$ it denotes, ignoring repetitions and out-of-range entries. Adjoin the empty word. For $U=(U_i)_{i<l}$ define
$$
c_U(x)=\{i:x\in U_i\}.
$$
A realization in dimension $d$ is a family of open convex subsets of $\mathbb R^d$ for which the **range** of $c_U$ is exactly the prescribed code. This includes incidence words attained only at boundaries. An empty label is allowed.

Write $R_d$ for existence of such a family. Write $E_d$ if the sets are unions of rational open balls specified by a single partial recursive program. On input the encoding of a pair $(i,b)$, the program halts precisely for the listed balls. A ball has a vector of signed numerators with one common positive denominator and radius $1/(n+1)$. This countable basis suffices. Let $R_*$ and $E_*$ quantify existentially over $d$. See [the public definitions](RecognitionTypes.lean).

**Theorem 1** ([Lean](MainTheorems.lean), `NeuralCode.both`). For each $d\geq 3$ the sets $R_d,R_*$ are $\Sigma^0_2$-complete and $E_d,E_*$ are $\Sigma^0_3$-complete. The maps used for hardness send an input to one finite code. The source may be any type in Lean’s `Type` equipped with a Mathlib `Primcodable` instance.

**Theorem 2** ([Lean](PairedRecognition.lean)). For predicates $A,B$ on a common such source there is a computable $F$ with, for every $x,d$,
$$
 R_d(F(x))\iff d\ge 3\ \land A(x),\qquad
 E_d(F(x))\iff d\ge 3\ \land B(x)
$$
if and only if $A$ is $\Sigma^0_2$, $B$ is $\Sigma^0_3$, and $B\subseteq A$. The forward construction can require the obstructions in Section 6 in every realization.

The quantifier convention is $\exists i\,\forall j$ and $\exists i\,\forall j\,\exists k$ over computable matrices. The conclusions concern existence of computable functions. Finite choices made separately for each source predicate can enter the function as constants. No bound on the practical size of a reduced code follows.

**Background and scope.** Bukh and Jeffs establish decidability in the plane. [Planar convex codes are decidable](https://arxiv.org/abs/2207.06290). Sun gives undecidability results via finite disjunctions of exact codes and includes a closed-set version. [Convex neural codes are undecidable in dimensions three and higher](https://hexagonmath.org/2612.09527v1). D'Ambrosio studies nonexistence of polyhedral models in any dimension. [A convex neural code with no open polyhedral realization in any dimension](https://hexagonmath.org/2612.05265v1). The present statements concern open convex sets. Historical priority and external review are separate questions.

## 2. Interfaces supplied by the geometric reduction

We recall the ingredients needed to see why the arithmetic and recovery lemmas below suffice.

* The ordinary upper test uses a finite tuple of integer bounds and a computable test at every finite resolution. Normalization and the finite mesh give the forward implication. A limit of compatible estimates on increasingly fine meshes yields a family with exactly the required words. The weak inequalities, including those controlling forbidden words, pass to the limit. See [Tables](Tables.lean), [Complete](Complete.lean) and [Statements](Statements.lean).
* For the effective test, quantify over one program for all labels and check its geometric conditions by a second-level universal test. The quantification over dimension, when present, can be included in the initial existential block. The coverage argument for missing words in [EffectiveUpper](EffectiveUpper.lean) is important because testing incidence at a dense sequence alone can miss an atom.
* The ordinary lower construction starts with a finite system on positive integers with moves $m\mapsto k_i m$, for fixed primes $k_i$. A particular power $k_i^e$ specifies the requested row. A partial run on reachable positions extracted from a realization satisfies the necessary goal and tail conditions. A successful full run gives a three-dimensional drawing. [MultipleRows](MultipleRows.lean) implements the $\Sigma^0_2$ test by such rows.
* For effective hardness, [BinaryExtension](BinaryExtension.lean) represents a $\Sigma^0_3$ test by computable extendibility of a partial binary prescription. A halting output zero prescribes one, and any other halting output prescribes zero. [EffectiveBoard](EffectiveBoard.lean) forces these bits on a persistent row. A total extension always exists set-theoretically. This observation is responsible for the ordinary positive promise on negative effective instances.
* The words near a finite window depend on a bounded prefix of the run. Outside it the variable slots have a common value. Stabilize the exterior in a cone of histories, then place a new row beyond the locked prefix. The inner window and the stabilized exterior specify a single joint word set. The serializer validates this set and emits a fixed impossible instance on failure. Successful drawings verify validity. This is the step converting the constrained problem into an ordinary exact code. See [Stabilization](Stabilization.lean), [FullImage](FullImage.lean), [Graft](Graft.lean) and [ExactRequest](ExactRequest.lean).

Three obligations remained in the earlier formal proof. The finite geometric word test must have a decision algorithm. Projective samples with suitable coefficients must have computable names. Finally the coefficients used to recover the program row must themselves be obtainable from the open presentation. We discharge these in order.

## 3. The real decision procedure

The concrete predicate in [FieldProgram](FieldProgram.lean) is
$$
 \forall M\in\mathbb R\ \exists p=(t,x,y,z)\in\mathbb R^4,\quad
 M\le t\quad\land\quad \operatorname{run}(c,p,[])=[1].
$$
The input $c$ is finite but its length is unrestricted. Arithmetic uses Lean's total division, so a zero denominator evaluates to zero. The conclusion [unbounded_primitive](OrdinaryComplete.lean) is a primitive recursive predicate on these codes. The proof also supplies elimination lemmas for individual real quantifiers. The theorem stated here uses the specific input language above.

### 3.1 A finite sign computation

Represent polynomial coefficients by names with primitive recursive operations and leave their real evaluation as a parameter. An access calculation can ask for signs of named expressions. The bounded list and branching operations in [SignAccess](SignAccess.lean) and [AccessLoop](AccessLoop.lean) preserve this representation. This separates the purely discrete computation from the later elimination of a real variable.

For a finite table of univariate polynomials and requested signs, form the product $P$ of the nonzero polynomials, using $1$ for the empty product. A realization of the table occurs in one of four ways. The two ends of the real line give the two eventual sign vectors. A root of $P$ gives a point of a zero set. If the point is in a bounded interval between consecutive distinct roots, all signs are constant there and Rolle's theorem supplies a root of $P'$ there. Zero polynomials keep sign zero. This proves the sampling lemma in [SignSamples](SignSamples.lean).

The issue is to perform root tests without accessing a real root. The signed query in [SignIndex](SignIndex.lean) has normalization
$$
 \operatorname{query}(P,Q)=\operatorname{index}(P,P'Q)
 =2\sum_{\substack{x\in\mathbb R\\ P(x)=0}}\operatorname{sgn} Q(x)
 \quad(P\ne0).
$$
The sum is over distinct roots. At a root of multiplicity $r$, factoring $P=(X-x)^r H$ leaves the principal term $rQ(x)/(X-x)$ in the quotient. A vanishing $Q(x)$ cancels this contribution. The positivity of $r$ accounts for the independence from multiplicity. The formal zero-set convention assigns the zero polynomial an empty set for this query.

Write $s=\operatorname{sgn}Q(x)$. The factors for a zero sign and a prescribed nonzero sign $\epsilon$ are respectively $2-2s^2$ and $s^2+\epsilon s$. Each gives two on success and zero on failure. Expand their product using multiplicativity of signs. Its sum over the roots is positive exactly if some root realizes the whole table. This reduces both root tests to integer combinations of signed queries.

[SignJumps](SignJumps.lean) telescopes jumps between the two tails. [IndexAlgorithm](IndexAlgorithm.lean) reduces the index by cancellation, swapping the roles of polynomials with the signed endpoint correction when required. Positive rescaling preserves signs. The recursion has an explicit discrete cost bound. [IndexAccess](IndexAccess.lean) implements the bounded recursion on coefficient lists, so degrees dropping under specialization are handled during the calculation.

### 3.2 From signs to programs

The sign tests yield [realizability of a sign table](SignRealizable.lean). Enumerating feasible finite sign choices removes one real variable at a time, as in [RealElim](RealElim.lean). A universal quantifier follows by complementation. The final coefficient domain has integer signs, evaluated by a primitive recursive test.

[FracAccess](FracAccess.lean) and [ProgramAccess](ProgramAccess.lean) simulate the stack by finite symbolic data, retaining the zero cases of division and branching on the required tests. The simulation is proved correct on the whole stack. Projecting the four coordinates and universally quantifying the threshold now proves the displayed decision theorem. The interface to the ordinary reduction is applied directly in [OrdinaryComplete](OrdinaryComplete.lean).

## 4. Computable points on a projective curve

A fast name for $f(i)$ returns a rational within $1/(n+1)$, uniformly in $i,n$. To combine names for continuous arithmetic operations, search for rational input neighbourhoods and an output rational whose error is certified on those neighbourhoods. The finite real tests decide the certificates. Continuity at the actual inputs proves termination. See [FastNames](FastNames.lean) and [FastField](FastField.lean).

The field of individually computable reals is closed under total inversion by a case split for a fixed real. For a variable sequence of divisors the construction of uniform names uses an explicit nonvanishing proof. No algorithm for equality of arbitrary computable reals is used.

The sampled homogeneous vector is quadratic in the integer address. At address $m$ it has the form
$$
 p+(m-1)a+(m^2-1)b.
$$
The addresses of a given row are primitive recursive. Apply the name operations coordinatewise, divide by the strictly positive final coordinate, and combine the finitely many coordinate errors at a dimension-dependent precision to obtain a Euclidean rational name. This proves [RealDec.computes](CurveNames.lean) with [VectorNames](VectorNames.lean).

## 5. Recovering normalized coefficients

Only positive membership evidence for labels is available. A rational homogeneous sample with positive height can be tested for membership in the sign labels by searching the certificate program. [Observations](Observations.lean) makes such observations into finite evidence.

Choose the rational normalization point supplied by the calibration argument. The seven directions of [Seven](Seven.lean) make the normalized form table unique. The finite observation lemma in [FiniteSigns](FiniteSigns.lean) bounds the diameter of all candidate tables after sufficiently many true observations. The proof also controls escape to infinity. Otherwise rescaling unbounded candidates would give a nonzero limiting direction inconsistent with uniqueness.

To approximate a chosen row applied to a rational vector, search over finite lists of certified observations and over rational answers. Accept when every table satisfying the finite constraints gives a value within the required tolerance. [FormBounds](FormBounds.lean) makes this a finite real test. The true table satisfies every certified observation, which proves soundness. Continuity of the desired linear functional and the finite diameter lemma supply a successful list, which proves termination. Evaluating on a rational basis recovers the coefficients. This gives [RealDec.extract](ExtractForms.lean).

A common positive projective scale cancels upon dehomogenization. The two preceding lemmas therefore supply the orbit data needed by the effective reduction. Reading the finitely many possible tile labels at those samples recovers the prescribed binary extension. For the converse, [OpenLabels](OpenLabels.lean) enumerates rational balls using the same decision procedure on the drawing constructed from a computable run.

## 6. Joining the reductions and strengthening the conclusions

[ConvexRecognition](ConvexRecognition.lean) instantiates all three interfaces. [MainTheorems](MainTheorems.lean) transports the statements to the definitions in Section 1. Coding a general input type into the naturals and decoding on the range gives hardness on every primitive recursively coded source. The empty source is handled separately. This proves Theorem 1.

For Theorem 2, the ordinary reduction can supply an effective model whenever its source holds, by the finite-history construction in [OrdinaryPositive](OrdinaryPositive.lean). The second reduction always supplies an ordinary three-dimensional model and supplies an effective model exactly on the second predicate. Take the disjoint union of their codes on disjoint label blocks, allowing the common empty word. Projecting any realization recovers both families. Conversely retain one point for every nonempty word in each family, cut each family down by a sufficiently large open cube, then translate into disjoint cubes. This preserves every required word. No mixed word appears. The cubes and translations can be rational, preserving effective presentations. The details are in [DisjointUnion](DisjointUnion.lean). The conjunction of the predicates is $B$ since $B\subseteq A$. Necessity follows by precomposition in dimension three and by forgetting the enumeration.

The strengthened promise uses two rows forced to have different signals. Along two progressions of one projective conic, the corresponding colour groups are disjoint. Finiteness selects recurrent labels and words. The paired barrier argument in [ExactAtoms](ExactAtoms.lean) and [AffineSection](AffineSection.lean) gives two incomparable words with infinitely many connected components on a common affine two-plane. In dimension three both full atoms have infinitely many components. The witnesses may depend on the realization.

Normalizing the conic near its limit gives an analytic arc swapping membership arbitrarily close to the limiting parameter. The eventual sign property for analytic functions rules out local semianalytic descriptions of either of the two selected labels and of their boundaries. The gauge comparison in [BoundaryAccumulation](BoundaryAccumulation.lean) gives accumulation of common boundary points. [GeometryTheorems](GeometryTheorems.lean) combines these conclusions. Under the disjoint union, nonempty atoms on the second block are unchanged. [UnionGeometry](UnionGeometry.lean) transfers the obstruction to Theorem 2.

As consequences, the ordinary-positive and effective-negative gap is $\Pi^0_3$-complete in the fixed and unrestricted forms stated in [MainTheorems](MainTheorems.lean). [OracleSeparation](OracleSeparation.lean) and [RelativeRecognition](RelativeRecognition.lean) also prove strict Turing separation and the relative semidecision statements. The latter use the graph of each oracle computation and a diagonal argument. These are separate formal results from the many-one reductions.

Finally [SampleEquiv](SampleEquiv.lean) gives the sample and rational-trace tests for open convex sets. [SemialgebraicModel](SemialgebraicModel.lean) proves that existence of a semialgebraic realization with arbitrary real coefficients implies existence of an effective realization of the same code in the same dimension. The new model may differ from the given one.

## 7. Verification boundary

The joint [statement log](ReviewUniform.log) includes the definitions and the reported assumptions. The certificate concerns the formal statements in this distribution. The expository deductions and the match between formal and intended definitions remain open to human scrutiny. No claim of a closed-convex classification, feasible runtime or independently refereed result is made.

