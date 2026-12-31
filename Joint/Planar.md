# Vertical sections and oracle spectra of planar open convex codes

Research draft · 31 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Recognition and comparison](PlaneComparison.lean) · [Sections with prescribed coordinates](SweepSlices.lean) · [Geometric reduction](SweepPlane.lean) · [How to verify](README.md#full-verification)

## Abstract

For finite open convex codes in the plane we give a vertical sweep proof of polygonal realizability. For a bounded family, one can shrink all the regions to polygonal regions, keep the exact sections on any prescribed finite set of vertical lines, and preserve the collection of codes seen on individual vertical lines. The number of inequalities per region is bounded in terms of the number of labels and the number of prescribed lines. We use effective real elimination to show that ordinary recognition, recognition by computably enumerable open sets, spectrum inclusion and spectrum equality in dimension two are all primitive recursive. A planar realization spectrum is empty or contains every oracle. We also determine the many-one degrees of comparisons with a task of arbitrary dimension on the other side.

## 1. Statements and context

For a family $U=(U_i)_{i<n}$ of open convex sets, a word is the set of indices of regions containing one point. The code consists of exactly the words attained at all points, including boundary points. The input is a finite table with the empty word implicit. Reordering entries, repeating them or listing out-of-range labels has no effect. Empty regions are allowed. In the recognition problem the regions need not be bounded.

Boris Bukh and R. Amzi Jeffs established planar decidability by proving a quantitative polygonal realization theorem. Their method passes through inclusion-minimal compact convex families. See [Planar Convex Codes Are Decidable, Theorem 1](https://arxiv.org/pdf/2207.06290#page=2) and the [published paper](https://doi.org/10.1137/22M1511187). The proof below uses a subdivision of the projection axis and gives a section-preserving statement. The section-preserving bounds below are larger than the Bukh–Jeffs bound for ordinary open recognition. A [separate counting argument](Exponential.md) gives a single exponential total bound for ordinary open realization and preserves containment for bounded inputs. The formal proof does not invoke their theorem as an axiom.

For a planar family define its **vertical code** at $x$ by

$$
\mathcal V_U(x)=
\big\{\{i:(x,y)\in U_i\}: y\in\mathbb R\big\}.
$$

The empty word in a vertical code is included exactly when witnessed. Write

$$
T(n)=4^n(2n+1)^{2n},\qquad
K(n,m)=2+2\big(T(n)(m+T(n)+2n+1)+1\big).
$$

**Theorem 1 (prescribed sections).** Suppose every $U_i$ is bounded. Given a set $D$ of $m$ real numbers there is a family $V$ in which each region is an intersection of at most $K(n,m)$ open half-planes, allowing redundant and constant inequalities, with the following properties.

1. $V_i\subseteq U_i$ for every $i$.
2. For every $x\in D$ and every real $y$, the word at $(x,y)$ is identical for $U$ and $V$.
3. The sets $\{\mathcal V_U(x):x\in\mathbb R\}$ and $\{\mathcal V_V(x):x\in\mathbb R\}$ coincide.

Part 3 concerns whole codes on individual lines. A matching line may be at a different abscissa. Part 2 keeps the actual points and labels on each specified line. For example, to keep two prescribed vertical cuts through a drawing, take their two coordinates in $D$. The theorem says nothing about computability of the coordinates of those cuts. See [vertical_preservation](SweepSlices.lean).

**Theorem 2 (recognition).** A finite code on $n$ labels has an open convex realization in the plane if and only if it has a presentation by at most $K(n,0)$ strict affine inequalities per label. Existence of a presentation with a supplied bound $k$ is primitive recursive jointly in $k$ and the code. Every realizable code has a realization by computably enumerable open convex sets. The proof selects a realization with primitive recursive membership tests on the standard rational sample points. This selection may change the geometry, including any prescribed sections from Theorem 1.

**Theorem 3 (spectra).** For a task $q$ consisting of a finite code and a dimension requirement, write $S(q)$ for the set of total oracles $Y:\mathbb N\to\mathbb N$ relative to which the task has a realization enumerated by rational balls. A single program must enumerate the labeled balls for all regions. Let $O(p)$ mean ordinary planar realizability, and write $S_2(p)$ for the planar spectrum. Then

$$
Y\in S_2(p)\iff O(p),\qquad
S_2(p)\subseteq S_2(r)\iff (O(p)\Rightarrow O(r)),
$$

$$
S_2(p)=S_2(r)\iff (O(p)\Leftrightarrow O(r)).
$$

These two comparison predicates and both recognition predicates are primitive recursive. The corresponding completeness results from [dimension at least three](SpectrumCompleteness.md) therefore stop at the plane. The statements `no_sigma2`, `no_sigma3` and `no_pi11` in [PlaneComparison](PlaneComparison.lean) prove the negative claims directly under computable many-one reductions.

## 2. Vertical envelopes

First take a bounded nonempty open convex set and its compact closure $C$. Its horizontal projection is a compact interval $[l,r]$. For $x$ in this interval let $f(x)$ be the least ordinate in the section of $C$, and $g(x)$ the minimum of $-y$ on that section. Convex combinations of minimizing points show that both functions are convex. They are continuous even at the endpoints. For example, the sublevel set of $f$ at height $c$ is the projection of $C\cap\{y\le c\}$, so it is closed. For the other semicontinuity, bound $f$ from above by its chord from the point in question to either end of the interval, on the side where that end is available.

The original set is precisely

$$
 l<x<r,\qquad f(x)<y<-g(x).
$$

Openness gives strict inequalities by vertical perturbation and openness of projection. Conversely, the strict inequalities persist on a neighborhood by continuity. The neighborhood lies in $C$ since every closed section contains the entire interval between its extremal points. The interior of the closure of a nonempty open convex set is the original set. An empty region can be represented by $l=r=0$ and zero functions. See [SweepStrip](SweepStrip.lean).

## 3. A bounded subdivision of the axis

For each label use the two endpoint functions $f_i,-g_i$. Their values outside the corresponding closed projection intervals may be assigned arbitrarily. An index is *active* at $x$ when $l_i<x<r_i$. For $a<b$ call it *live* if $l_i<b$ and $a<r_i$. The protected coordinates include all $l_i,r_i$. In a gap between successive knots the live indices are exactly the active indices at every interior point.

Choose a finite set of protected coordinates $S$. A step $[a,b]$ may contain no point of $S$ in its interior. One endpoint $d$ must have every live index active. With $c$ the other endpoint, every strict comparison between endpoint heights of labels active at $d$ that holds at $c$ must also hold at $d$. Thus ties can split on going from $c$ to $d$.

For each $c$, every sufficiently nearby $d$ gives an admissible step with $d$ as the designated endpoint. Indeed, strict comparisons persist by continuity on the closed domains. A label whose closed domain misses $c$ stays inactive nearby. If $c<d$, a live label satisfies $l_i<d$ and $c<r_i$, so for sufficiently close $d$ it also satisfies $d<r_i$. The other direction is symmetric. Finiteness lets us impose the conditions simultaneously.

A finite increasing walk exists between two prescribed bounding coordinates. Take the supremum of endpoints reachable from the left by finite walks. A reachable point just to the left of the supremum can step to it using the supremum as the center of the local construction. If the supremum is short of the right bound, one more step contradicts maximality. This proof permits infinitely many crossings in the original family.

To bound the shortest walk, record at each knot the following finite data.

* The truth values of $l_i<x$ and $x<r_i$ for each label.
* For each of the $2n$ endpoint heights, the number of heights strictly below it. These ranks encode every strict comparison, including the information about ties.
* The number of protected coordinates at most $x$.

There are at most $T(n)(|S|+1)$ states. If two knots $x<y$ before the last have the same state, delete all knots in $(x,y]$. No protected coordinate lies in this interval. The step from $y$ to its successor can start at $x$ because the state preserves both the active flags and the required comparisons. This contradicts shortest length. Hence there are at most $T(n)(|S|+1)+1$ knots. See [SweepAxis](SweepAxis.lean), [SweepOrder](SweepOrder.lean) and the rank refinement `compact_walk` in [SweepSlices](SweepSlices.lean).

## 4. Why interpolation preserves the vertical codes

Interpolate the heights linearly across each gap. At every interior point the weak order of the live endpoint heights is exactly the order at the designated endpoint. A strict inequality there is weak in the same direction at the other end, hence becomes strict under every combination with both weights positive. A tie there must already hold at the other end.

Two finite lists of heights with the same strict comparisons admit the same cuts by a real number. A cut at a height is sent to the corresponding height, including its entire tied block. For a cut strictly between heights choose a real between the largest lower and smallest upper image values. The unbounded cases only require one inequality. This works in both directions. Since the open intervals use strict tests on both sides, the entire vertical code is preserved, even for a word witnessed only at an endpoint height.

At a knot, keep the original section. On a gap, the designated endpoint belongs to the open projection of every live label. Each label active at that endpoint is also live. Thus every new vertical code occurred in the original family. For the reverse inclusion, protect one representative abscissa of each state consisting of just the first two entries of the data in Section 3. Equal states have equal vertical codes by the same argument about cuts. This adds at most $T(n)$ coordinates. Together with $D$ and the projection endpoints we have at most $m+T(n)+2n$ protected coordinates.

## 5. Global half-planes

For a convex lower envelope $f$ on $[l,r]$, extend each chord line across the whole plane. For consecutive knots $a<b$ within the domain its value is

$$
L_{ab}(x)=\frac{(b-x)f(a)+(x-a)f(b)}{b-a}.
$$

At every other knot of the domain, the extended line is at most the original height by the convex secant inequality. It agrees at its own endpoints. By linearity, on each gap the chord of that gap dominates all the other chord lines. Thus the strict lower test on the interpolant is precisely the intersection of the global half-plane tests $L_{ab}(x)<y$. The upper envelope works by applying the same construction to $g$ and $-y$. Each interpolated lower envelope is at least the original one, so the new regions are subsets of their originals.

There are two vertical inequalities and at most two chord inequalities per knot for each label. One position per endpoint function and left knot suffices because the successor is unique. Fill unused positions with $0<1$. This proves Theorem 1. See [SweepLines](SweepLines.lean) and [SweepSlices](SweepSlices.lean).

For an unbounded realization, choose one point witnessing each word of the finite code. Intersect all regions with a common open ball containing these representatives. Inside the ball nothing changes. Outside it the only word is the empty word, already required. Now apply Theorem 1 with $D=\varnothing$. The code is the union of all vertical codes. This proves `PlaneCode.smaller`.

The independent proof `PlaneCode.polygonal` in [SweepPlane](SweepPlane.lean) protects one representative per word and stores the full matrix of strict comparisons. The bound used there and in the decision proof is

$$
2+2\big(4^n 2^{4n^2}(2^n+2n+1)+1\big).
$$

Both explicit bounds are primitive recursive. The rank bound with no additional prescribed lines grows as $2^{O(n\log(n+1))}$. We make no claim of optimality.

## 6. Exact real tests and effective witnesses

For a supplied budget $k$, give each label $k$ triples of real coefficients. To verify a table, require each listed word to have a witness $(x,y)$, and require at every $(x,y)$ that some listed word gives exactly its membership pattern. These quantifiers include points on all the bounding lines. Strict inequalities guarantee openness and convexity even for inconsistent systems. The coefficients are indexed by natural numbers, using a fixed coding of the label, inequality and coefficient. Only finitely many slots are queried in each test.

The elimination proof must handle a variable number of real parameters. The following details explain the uniformity and the extraction of a computably presentable model.

1. [PlaneField](PlaneField.lean) presents multivariate polynomials as lists of integer coefficients and lists of variable indices. Substituting one fresh real variable for a selected coordinate gives a univariate polynomial with polynomial coefficients in the remaining parameters. All the operations on names are primitive recursive.
2. [PlaneDecision](PlaneDecision.lean) turns a finite sign computation into a disjunction of acceptable sign tables. A primitive recursive step eliminates one variable by the real elimination procedure from the pinned source dependencies. Each step returns the same type of finite table. Folding over the list of all coordinates mentioned in the initial table therefore handles an input-dependent number of variables. Any unused parameters can be set to one.
3. Say an assignment is *good* when the sign of every polynomial at that assignment is a primitive recursive function of its name. The all-ones assignment is good. To lift an existential step at a good assignment, take a real witness and consider all the univariate polynomials queried in that step. If the witness is a root of a nonzero queried polynomial, choose a rational interval isolating it among that polynomial's roots. Otherwise choose a rational number sufficiently near the witness to preserve all signs. There are only finitely many roots to avoid. In either case the chosen real is specified uniquely by a finite real test over the current assignment. To compute the sign of any new polynomial, quantify over the unique real satisfying that specification and use one-variable elimination again. Updating the assignment preserves goodness. Induction gives `PlaneField.witness`.
4. For such coefficients membership of each canonical rational sample in each region is primitive recursive. In an open set the positive samples are dense. The verified conversion in the bundled `SampleAccess` library turns dense enumerable samples of open convex sets into one program enumerating labeled rational balls. This proves `PlaneCode.effective` in [PlaneCode](PlaneCode.lean).

The selection in step 3 is existential for each solvable input. The decision predicate is uniform. This proof does not extract a single executable selector of coefficient programs for all codes. In particular, rounding real coefficients to nearby rationals without preserving the sign constraints would not suffice.

## 7. One planar input and one arbitrary task

Let $A(q)$ mean ordinary realizability of the other task and $E(q)$ effective realizability in its own mode. The mode may specify a fixed dimension or allow any finite dimension. A task has a nonempty spectrum exactly when $A(q)$ holds. Its spectrum is full exactly when $E(q)$ holds. Together with Theorem 3 these facts give the following table.

| Question | Equivalent condition | Many-one degree when both inputs vary |
|---|---|---|
| $S_2(p)\subseteq S(q)$ | $O(p)\Rightarrow E(q)$ | Effective recognition |
| $S(q)\subseteq S_2(p)$ | $A(q)\Rightarrow O(p)$ | Ordinary nonrealizability |
| $S_2(p)=S(q)$ | $E(q)$ if $O(p)$, otherwise $\neg A(q)$ | Disjoint sum of the preceding two problems |

For the upper reductions, decide $O(p)$ and use the displayed formulas. In an automatic yes case one may output a fixed yes instance. Conversely there is a fixed planar input with full spectrum and a fixed one with empty spectrum. Choosing them gives the reverse reductions. For equality one chooses the planar input according to the tag of the disjoint sum. These are the statements `mixed_formula` and `mixed_degrees`.

The complement of each mixed predicate is lightface coanalytic. This uses the earlier tree bounds for ordinary realizability and failure of effective realizability, with a primitive recursive case split. By the verified diagonal argument in [SpectrumBoundary](SpectrumBoundary.lean), none of the mixed predicates is lightface $\Pi^1_1$-complete. A mixed comparison can still be undecidable. See `mixed_not_complete` in [PlaneComparison](PlaneComparison.lean).

## 8. Verification and scope

The public theorem `PlaneCode.planar` states the joint recognition and comparison result using the original predicates `NeuralCode.Ordinary`, `NeuralCode.Effective` and `PositiveInfo.WithOracle`. The statements pertain to **open** regions in dimension two. The new geometric proof covers unbounded regions for recognition and requires compact closures for the prescribed-section theorem.

The [verification guide](README.md#full-verification) lists the pinned Lean and Mathlib versions, per-module axiom checks and full dependency replay. The [combined log](ProjectReplay.log) records the replay of the incremental objects. Primitive recursiveness here is a statement in the unbounded mathematical model of computation. No practical running-time guarantee follows. This research draft has not been independently peer reviewed. Priority for the section-preserving statement has not been established.
