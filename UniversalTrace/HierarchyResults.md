# The two hierarchy questions

## Verified statements

The two recognition problems have different witnesses. Ordinary recognition allows arbitrary open convex sets. Effective recognition asks for a program enumerating rational balls whose unions are the labels. All codes are finite, and the empty word is included. Each word is read as a set of indices below the stated label count.

### A uniform upper bound for effective recognition

[EffectiveUpper.lean](EffectiveUpper.lean) defines a label by a partial recursive program on tagged ball descriptions. A description specifies a rational center using a common positive denominator, and a radius $1/(m+1)$. This is the basis used in the formal theorem. The conventional equivalence with enumerations of rational open boxes is not a prerequisite for the theorem. One can pass between the bases by enumerating closures of basic sets contained strictly inside a listed basic set.

For a program $c$, write $H_i(s,x,r)$ when one of the first $s$ ball descriptions is accepted for label $i$ within $s$ steps and the distance from $x$ to its center plus $r$ is less than its radius. Margin $r$ may be negative in the finite approximation. The triangle inequality transports a test of margin $r$ to a new point with the margin reduced by the displacement.

Use the finite meshes of [Tables.lean](Tables.lean) and [Complete.lean](Complete.lean), with error $\varepsilon_k=(d+1)/(k+1)$. A test for word $w$ with bound $s$ at resolution $k$ seeks a grid point $x$ of norm at most $s$ satisfying

$$
H_i(s,x,1/(s+1)-\varepsilon_k)\quad(i\in w),\qquad
\neg H_i(k,x,\varepsilon_k)\quad(i\notin w).
$$

An actual witness yields these conditions for all sufficiently large $s$ and every $k$ by snapping to the grid. Conversely, validity at one fixed $s$ for all $k$ yields a converging family along the fixed ultrafilter used in the compactness proof. At the limit each active membership keeps a strictly positive buffer. An inactive label containing the limit would eventually be detected by its fixed witnessing ball. The same argument detects a failure of midpoint closure with two active grid points and an inactive midpoint. For open sets midpoint closure implies convexity by bisection with a common open margin at the endpoints.

The entire recognition test has the following quantifiers.

1. Choose the program and a uniform witness bound for the finitely many listed words.
2. Challenge it with a resolution, an arbitrary word and a label. The resolution doubles as a proposed bound for a forbidden word or midpoint failure.
3. Return resolutions ruling out the proposed failures whenever relevant. Also check the listed words at the challenge resolution.

All tests translate to primitive recursive predicates. For strict ball tests the proof checks positivity of the residual radius before comparing squares. Mixed denominators, midpoint coordinates and bounded program evaluation are included in the matrix. The theorems **CEBalls.uniform**, **CEBalls.fixed** and **CEBalls.unrestricted** give a $\Sigma^0_3$ upper bound when the dimension is included in the input, when it is fixed, and when it is existentially quantified.

### A complete problem with independent binary constraints

[BinaryExtension.lean](BinaryExtension.lean) studies the following problem. Given a partial program $c$, does there exist a total computable bit sequence $g$ such that, whenever $c(j)$ halts, $g(j)$ is one for output zero and zero otherwise? Every program admits a sequence when computability is dropped.

For $P(e)\iff\exists a\,\forall b\,\exists t\,R(e,a,b,t)$, with primitive recursive $R$, let

$$
F(n,m,s)\iff\exists a\le n\ \forall b<m\ \exists t<s\ R(e,a,b,t).
$$

For $j=\langle n,m\rangle$, demand disagreement with the $n$th program on input $j$ if that program has halted by stage $s$ and $F(n,m,s)$ holds while $F(n,m+1,s)$ fails. All demands on one position agree. The partial program is obtained by searching for a demand, with the input parameter compiled by parameter substitution.

If none of the first $n+1$ proposed witnesses works, attainable lengths have a maximum $m$. Eventually that row is permanently stuck there. A total binary program with index $n$ then fails at its own position. Conversely take the least successful witness $a$. For $n<a$ only finitely many positions can ever impose a demand. Hard-code a large enough stage covering these finite exceptions. For $n\ge a$ wait until $F(n,m+1,s)$ holds, after which no new demand at that position is possible. Reading the simulated output at that stage satisfies all earlier demands. This proves **BinaryExtension.complete**. The upper bound explicitly quantifies a total bit program and tests all finite observations.

### One fixed multiplicative board

[EffectiveBoard.lean](EffectiveBoard.lean) transports binary extension to fixed finite colours and local rules on integer sites. Edges multiply the site by one of finitely many distinct primes. There is a distinguished start, a request at a prime power, and a requirement of finitely many marked sites. Two variants require a full run or only enforce edges and eventual silence at reachable sites. In the weak effective problem the colouring is defined computably on all integers, although only the reachable constraints are imposed.

Theorem **EffectiveBoard.complete** proves many-one $\Sigma^0_3$ completeness for both effective variants. The rules are fixed before the input is chosen. Every input has an ordinary full run. The proof includes delayed activation, its finite-prefix independence, and the extraction of a computable binary sequence. The geometric application is in [UniversalTrace.md](UniversalTrace.md).

### Simultaneous requests and a fixed three-dimensional template

[MultipleRows.lean](MultipleRows.lean) constructs an effective colouring that works for all inputs of one $\Sigma^0_2$ problem. A primitive recursive alarm records the first stage witnessing each finite exhaustion of failed candidates. True requests raise only finitely many alarms. Distinct prime-power rows carry independently propagated flags. Finite sets of true requests have a common run, while even a partial run with a selected row and eventual silence implies that the request was true.

A history contains a finite list and a cutoff below which later extensions cannot change membership. A fresh input is paired with a number above the cutoff. The finite dependence bound of [Locality.lean](Locality.lean) freezes all base labels in the calibrated window. The threshold sign may move in either direction when the homogeneous weight changes sign. Pairing it with the weight sign converts it to one decreasing bit. The finite stabilization lemma then yields one exterior set of **base** words, independent of the new true request. This is **MultipleRows.Plan.projected**.

The theorem **MultipleRows.universal_template** gives a single fixed finite template. Given just a length, existence of a three-dimensional drawing and existence of an admissible exact code realizable in some finite dimension are equivalent and $\Sigma^0_2$-complete under primitive recursive many-one reductions. A template imposes finite rules on words and their base projections. Many different exact-code lists can satisfy the same template at the given length.

## What remains for the requested recognition theorems

* **A single exact-code reduction in dimension three.** The uniform exterior theorem controls the fixed base labels. The input-dependent slot labels occur in the drawing but the theorem does not select their joint exterior words. The proof still needs either a verified localization of the readout and an effective enumeration of all joint interior words, or another way to compute a single complete list without a truth oracle. A many-one reduction to a template does not produce this list.
* **Effective open recognition.** [OrbitRead.lean](OrbitRead.lean) proves that c.e. colour labels at computably approximated orbit points give computable bits. The recovery theorem explicitly takes the approximation hypothesis. Obtaining a suitable effective calibration from arbitrary c.e. presentations requires further work. The positive direction also needs a c.e. presentation of the source regions and an exact computable output construction. The effective board theorem alone does not prove hardness for effective geometric recognition.
* **Scope of the single-code trace theorem.** Its code is fixed once by classical existence. The theorem is unconditional and concerns every realization. A uniform reduction would need to output a code computably for every input, a different quantifier requirement.

