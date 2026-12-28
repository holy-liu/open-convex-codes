# A universal trace on the boundary of a single convex label

**Research note · 28 December 2026**

## 1. The result

Given a finite indexed family of open convex sets $U_0,\ldots,U_{n-1}$ in $\mathbb R^d$, its **exact code** consists of the subsets $\{i:x\in U_i\}$ attained as $x$ ranges over the whole space. The codes below include the empty word. All dimensions are finite.

**Theorem.** There exist a finite exact code $C$ realizable in $\mathbb R^3$, one of its labels $i$, and a prime $b$ with the following property. In *every* open convex realization of $C$ in *any* dimension there are three vectors $p,q,r\in\mathbb R^{d+1}$. Write $H(t)=p+tq+t^2r$ and let $\gamma(t)$ be the first $d$ coordinates of $H(t)$ divided by its last coordinate wherever that coordinate is positive.

The denominator is positive at zero and at all $b^{-j}$ for $j\ge0$. The samples $\gamma(b^{-j})$ converge to $\gamma(0)\in\partial U_i$. The set

$$
D=\{j\ge0:\gamma(b^{-j})\in U_i\}
$$

is noncomputable. For **every pair** of disjoint computably enumerable sets $A,B\subseteq\mathbb N$ there are positive integers $\ell,k$ such that

$$
j\in A\Longrightarrow \ell+kj\in D,\qquad
j\in B\Longrightarrow \ell+kj\notin D.
$$

One curve works for all pairs in the given realization. Only the arithmetic progression changes with the pair. Equivalently, the corresponding parameters form the exact geometric sequence $b^{-\ell}(b^{-k})^j$.

The machine-checked statement is [GeometricTracks.universal_progressions](GeometricTracks.lean). Its additional interpreter clause specifies the progression for each individual partial program. The initial existential choices are classical. This proof does not print a concrete list of all words of $C$.

### Two consequences

* Take $A$ to be a decidable set and $B$ its complement. The trace contains the entire characteristic sequence of $A$ along an arithmetic progression, including its first term. For example it contains the prime indicator and the indicator of the squares, each on its own progression.
* A semialgebraic label cannot have this trace. Substituting $\gamma$ into finitely many polynomial signs, then clearing the positive denominator near zero, gives finitely many one-variable polynomial signs. Each sign stabilizes to the right of zero. This would make $D$ eventually constant. This last implication is an elementary consequence of the Lean statement.

The coefficients can depend on the realization and may be noncomputable. The result does not imply that deciding membership at *rational points* of every model is impossible. A trace that separates two c.e. sets also need not decide which points belong to neither. No conclusion about a solution of the halting problem is intended.

## 2. How to read the formal proof

### A universal partial binary specification on arithmetic progressions

Fix a prime $a$ from the sequence of pairwise distinct primes used in the board construction. Give machine number $m$ the indices

$$
\tau(m,j)=a^m(aj+1)=a^m+a^{m+1}j.
$$

The valuation at $a$ recovers $m$. Two integer divisions recover $j$. These computations are primitive recursive. A single partial program $E$ recovers the two indices and simulates the indexed program on $j$. The formal proof uses the enumeration of partial recursive programs in Mathlib. For its program code $c$, put $m=\operatorname{encode}(c)$.

Consider a set $D$ subject to the following requirements. When $c(j)$ terminates with output $v$, require

$$
\tau(m,j)\in D \quad\Longleftrightarrow\quad v=0.
$$

There is no condition from a divergent computation. For disjoint c.e. sets, run their enumerations until the input appears. Output zero on the first side and one on the second. Disjointness guarantees consistency. The corresponding progression separates the pair.

If $D$ were decidable, a total program could output one on input $m$ if $\tau(m,m)\in D$ and zero otherwise. Using its own index gives a contradiction. The tests using the constant zero and constant one programs also give arbitrarily late terms inside and outside the label.

### Enforcing the specification with finite local rules

[TrackedTape.lean](TrackedTape.lean) strengthens the earlier [tape construction](Three.lean). On the grid of vectors of natural numbers with finite support, a finite reference colouring is accompanied by a Boolean test. Another colouring copies the origin and every directed neighbouring pair from the reference. For a prescribed primitive recursive predicate, a true instance forces the test in every copy. On the reference colouring, the implication holds in both directions.

It matters that the reference colouring itself be effective. For composition the proof stores only the final result of a simultaneous projection. It proves that the output bit is primitive recursive, and that it is independent of each discarded coordinate. Storing intermediate projections of arbitrary decidable relations could introduce undecidable predicates. Primitive recursion uses separate input and output axes, and the copy rule propagates the verified equalities. The theorem concerning valuations transfers this effectivity to the integer sites of the board.

[EffectiveBoard.lean](EffectiveBoard.lean) uses two such tests. At a site with distinguished coordinates $(e,j,t)$ they detect that program $e$ on input $j$ has returned zero or a nonzero value within $t$ steps. Multiplication of a positive integer site by a designated prime increments the corresponding valuation. The other coordinates support the finite simulation.

A distinguished row begins at the site corresponding to $e$. A seed moves along the time axis. An inactive seed is marked. Finitely many marks imply that at some time $t_0$ the seed is active. Activeness at this time propagates to every bit position $j$. Thereafter the bit at each position must persist. The local tests therefore force the correct bit even for computations that halt after $t_0$. A bit that has been set too early cannot be corrected later.

Conversely every program has an ordinary completion, by choosing values on the unconstrained positions. Using the reference colouring and these bits gives a run, and activation can be delayed past any finite observation. For a computable completion the run is computable. The proof of the universal trace uses the ordinary existence direction for the single universal program $E$.

### From the board to an exact code

This step uses the fixed three-dimensional slice, separator calibration, and tail extraction in [Three.lean](Three.lean) and [Hierarchy.lean](Hierarchy.lean). A template checks the words of a drawing and the set of base words it realizes. Its extraction produces a partial run whose edge constraints hold on all sites reachable by the designated prime multiplications. The seed, time and position sites used above are all reachable. A threshold label guarantees eventual absence of marks on these sites.

There are two separate issues in passing from the board to a **single label of a single exact code**.

1. A finite union of tile regions need not be convex. [SingleLabel.lean](SingleLabel.lean) adds a fresh open convex hue region, using the same convex interpolation construction as for the tiles but colouring the sites by their output bit. On a word containing the carrier and omitting the exceptional region, the interpolation theorem identifies a unique nearby integer. Both the tile and the added hue use this same integer. The agreement follows because each distance is less than twice the width and the width is at most $1/100$. Thus a condition on finite words ties the extra label to the selected bit on precisely the part where it is read. Global convexity of the new label comes from its own construction.
2. Choose one three-dimensional source drawing. Record its *entire* exact code, including boundary words. The augmented template accepts that list. In any other realization of this very list, the same indexing recovers a drawing that passes the template, since both the individual words and their set agree. The designated label is the same index in every realization. This uses [OrbitRead.recoverDrawing](OrbitRead.lean) and the two implications in the definition of an exact code.

### Sampling near a single boundary point

In any recovered drawing the calibrated homogeneous sample has the form

$$
X(n)=v+(n-1)x+(n^2-1)y.
$$

The center condition yields $y_{d+1}>0$. The chosen row at activation time $t_0$ is sampled at $n=A b^j$ with $A>0$ an integer and $b$ the position prime. The witness $A$ may depend on the realization. The forced bit at every position agrees with membership in the extra label. All sampled denominators are positive by the carrier condition.

Multiplying the homogeneous vector by $b^{-2j}>0$ preserves its affine projection. With $t=b^{-j}$ the result is

$$
A^2 y+t A x+t^2(v-x-y).
$$

This identifies $p,q,r$ in the theorem and gives convergence by continuity at zero. Since both the inside and outside indices are unbounded, the limit belongs to the frontier. The affine progression encoding above completes the proof.

## 3. Comparison and priority limits

* [Ian D’Ambrosio, *A convex neural code with no open polyhedral realization in any dimension*](https://hexagonmath.org/pdf/2612.05265v1), uses a forced rotation and a planar section to exclude polyhedrality.
* [Zhenyu Sun, *Convex neural codes are undecidable in dimensions three and higher*](https://hexagonmath.org/2612.09527v1), includes a theorem on defining the integers using the ordered real field expanded by one designated set and real parameters. The comparison here uses the locally archived v1 source, especially the theorem labelled “thm:tame”.
* The [earlier project manuscript](https://github.com/holy-liu/open-convex-codes/blob/fee08e7e60726949c2945a7563a6daf6ecd4042e/Undecidability.md) already treats alternating samples, computation and the obstruction to tame realizations. The stronger requirement here is direct membership in a single preassigned open convex set along one quadratic curve, with every disjoint c.e. pair separated on a full arithmetic progression of the sample indices.

Definability in an expanded field and the direct sampling property impose different requirements. No implication between the respective full theorems is asserted. The search was limited. The formal proof establishes the statement relative to its imports. It does not resolve priority, novelty, or publication significance.

