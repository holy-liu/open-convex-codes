# Single exponential polygonal realizations of planar open convex codes

[Total upper bound](ExpTotal.lean) · [Two-sided bound](ExpSharp.lean) · [Counting lemma](ExpCharge.lean) · [Verification](README.md)

**Abstract.** Let $C$ be the exact code of $n$ open convex sets in the plane and suppose $\varnothing\in C$. We construct a realization with bounded open polygonal regions using at most $20\cdot6^n$ strict affine inequalities in total. The input regions may be unbounded. For bounded inputs each output region can be chosen inside the corresponding input region. Conversely a presentation by $S$ inequalities in total has at most $(2S+1)(2n+1)$ words. The full code occurs, so worst-case size is $2^{\Theta(n)}$. The main step counts exposed points for all subfamilies at once. Each label has three possible states. Storing one bit on each present label makes a map between subfamilies injective.

**Subsequent improvement.** [Counting outside witness words](Four.md) refines the argument to give a total bound of $34n\,4^n$ for the open model and extends it to the closed model.

## 1. Statement and comparison

The word at $z$ in a family $U$ is $\{i:z\in U_i\}$. Its code consists of all such words over the entire plane, including words witnessed only on boundaries. We count distinct words, writing $m=|C|$. The Lean input lists the labels and words, with the empty word implicit. The realization must witness that word as well. This condition matters for unbounded inputs.

Let $S(n)$ be the least total budget that works for every such open convex code on $n$ labels. We count strict affine inequalities, summed over labels, with each region required to have compact closure. A constraint used on two different labels is charged twice. Empty regions, redundant inequalities and constant inequalities are allowed.

**Theorem 1.** Every such code admits a presentation with total cost at most

$$
6n+2\cdot3^n(m+2n+4n^2)\le 20\cdot6^n.
$$

For a bounded input we may require $V_i\subseteq U_i$ for all labels. The [formal upper bound](ExpTotal.lean) is `ExpSweep.total`, with the containment statement in `ExpSweep.contained`.

**Theorem 2.** Every presentation by $s$ strict affine inequalities in total, even without boundedness, has at most $(2s+1)(2n+1)$ words. In particular,

$$
\frac12\left(\frac{2^n}{2n+1}-1\right)\ \le\ S(n)\ \le\ 20\cdot6^n.
$$

The [formal two-sided theorem](ExpSharp.lean) is `ExpLower.sharp_order`. It uses the equivalent integer inequality $2^n\le(2S(n)+1)(2n+1)$. Thus $\log S(n)=\Theta(n)$ as $n$ tends to infinity. These bounds leave the optimal exponential base open.

**Relation to polygon vertices.** Each nonempty bounded intersection of finitely many strict half-planes is the interior of a convex polygon. To see this, close the inequalities and join any point of the resulting closed intersection to a point satisfying them strictly. Every point of the segment except possibly the first satisfies them strictly. This identifies the closed intersection with the closure of the open region, after discarding trivial constants. Each side lies on a supporting line from the presentation, and a fixed line contributes at most one side after collinear pieces are merged. The number of vertices equals the number of sides. Conversely a polygon interior has one strict inequality per side. Empty labels can be omitted in this comparison and then restored as empty regions. In particular the upper bound applies to total vertices, and the lower example uses every label. This elementary translation is given here in prose. The Lean metric is the number of strict affine inequalities.

Bukh and Jeffs proved the polygonal realization theorem and decidability in the plane. Their [Theorem 1(ii)](https://arxiv.org/pdf/2207.06290#page=2) bounds total vertices in the open case by $4\cdot6^n(n+1)!$. They ask whether factorial growth is necessary in the [sharpness discussion](https://arxiv.org/pdf/2207.06290#page=3). Theorem 1 removes that factor for open realizations. Their Theorem 2 treats closed polygons. We give a direct count for strict inequalities. The extremal-direction argument in [their Lemma 8](https://arxiv.org/pdf/2207.06290#page=7) motivates the counting step below. There is no assertion here about the optimal bound for closed codes.

## 2. A finite auxiliary sweep

We first give the geometric setup used by the Lean proof. The [earlier sweep construction](Planar.md) provides a finite subdivision. Its size will not enter the final estimate.

Choose a point witnessing each word. If necessary, intersect all regions with the same large open ball containing these points. Outside the ball the only word is empty, so the code is unchanged. Each bounded open convex region has the form

$$
\ell_i<x<r_i,\qquad f_i(x)<y<-g_i(x),
$$

where $f_i,g_i$ are continuous convex functions on the closed interval $I_i=[\ell_i,r_i]$. Take the minimum of the vertical coordinate and the minimum of its negative on sections of the compact closure. Convexity gives the convex function inequalities. Compactness and interpolation toward an interior section give continuity at the ends. Empty regions use a degenerate interval. See [SweepStrip](SweepStrip.lean).

Take $T$ to contain the projection endpoints and the witness abscissas, so $|T|\le m+2n$. Enlarge it to a finite knot set $K$. For consecutive $a<b$ of $K$ call a label live if $\ell_i<b$ and $a<r_i$. Both ends then belong to $I_i$. The subdivision has an ordering $(c,d)$ of the two ends for which

1. every live label is active at $d$, meaning $\ell_i<d<r_i$, and
2. every strict comparison of live endpoint heights $f_i,-g_i$ at $c$ remains strict at $d$.

Such a subdivision follows from continuity and finiteness. At a given abscissa, comparisons that are strict there persist sufficiently close on either side. On a short one-sided interval the live labels are active at the other end. One can also avoid all points of $T$ in the interior of that interval. The local-to-finite argument is in [SweepAxis](SweepAxis.lean) and [SweepOrder](SweepOrder.lean).

Between consecutive knots interpolate the endpoint functions linearly. On each open gap the strict order of the interpolated heights is exactly the order at $d$, including ties. Any cut of this finite ordered list by a height can therefore be reproduced at $d$. At knots take the actual values and use the strict projection test. These rules give no new words. The remaining challenge is to use far fewer knots while preserving this conclusion.

## 3. Raising the two convex boundaries

For every ordered pair $i,j$, consider the knots in $I_i\cap I_j$ where

$$
f_i+g_j<0,\qquad\text{or, separately,}\qquad f_i+g_j\le0.
$$

For each of the two tests protect the first and last successful knot whenever there is one. Add these to $T$ to obtain $D\subseteq K$, with

$$
|D|\le m+2n+4n^2.
$$

The two tests distinguish overlap from contact. A tie at one end of a gap must not become a reversed inequality.

For the lower family consider all continuous convex $u_i$ on $I_i$ satisfying the following conditions.

* $u_i\ge f_i$ on the entire domain.
* $u_i=f_i$ at the protected knots in the domain.
* At any knot on both domains, $f_i\le f_j$ implies $u_i\le u_j$.

The original family is admissible. Take the pointwise supremum over admissible families. It is finite on the domains because endpoint values are fixed and the chord bounds the interior from above. It is convex and preserves all three conditions. For continuity, any strict lower bound at a point is beaten there by some continuous candidate and remains beaten nearby. Convex interpolation gives the upper semicontinuity on the closed interval, including at either endpoint. This gives a greatest family $u$. Apply the same construction independently to $g$ to obtain $v$. See [ExpRaise](ExpRaise.lean).

At a knot the two cross comparisons survive these independent choices. For example, at every originally strict overlap $u_i+v_j<0$. Indeed, on the common domain the sum is convex, and at the two protected extremes for this test it equals the original sum. The weak test works identically. The reverse implications follow from the pointwise increases.

**Cut lemma.** On a finite set of labels let $f,g,u,v$ now denote lists of values. Assume $u\ge f$, $v\ge g$, preservation of the two weak within-list orders, and
$f_i+g_j<0\Rightarrow u_i+v_j<0$. For every real $y$ there is a real $z$ such that, simultaneously for each $i$,

$$
u_i<y\iff f_i<z,\qquad v_i<-y\iff g_i<-z.
$$

If $f_j<y\le u_j$ for some $j$, minimize $f_l$ over $l$ with $y\le u_l$ and put $z=f_l<y$. The first equivalence follows from minimality and the preserved weak order. If $v_i<-y$ then $g_i<-z$ by monotonicity. Conversely $g_i<-z$ gives $u_l+v_i<0$, so $v_i<-y$. If the second list instead requires adjustment, exchange the lists and negate the cut. If neither requires adjustment use $z=y$. See `ExpSweep.cut` in [ExpCorners](ExpCorners.lean).

Use the lemma at each knot on the active labels. It also applies to interpolated values in an open gap. A weak comparison of old interpolated heights holds at both ends because the order at $d$ refines that at $c$. Thus the within-list orders survive interpolation of the new functions. A strict cross overlap in the old interpolation is weak at both ends and strict at least at one end. The two protected tests preserve exactly what is needed for strict overlap in the new interpolation. Applying the cut lemma and then the old sweep reproduces every new word in the input. On $T$ the functions have not changed, so every original witness remains. This proves exactness, including contacts and multiple ties. See [ExpTransfer](ExpTransfer.lean).

## 4. Counting exposed knots for all subfamilies

Work with one greatest family $u$. For each label use the finite set of its graph points at knots in its domain. A slope $p$ is regular if the scores $u_i(x)-px$ never tie at different abscissas, even across different labels. Only finitely many slopes are excluded. For a nonempty set $A$ of labels call $x$ exposed if some regular slope achieves its minimum over these graph points at $x$. There may be several minimizing labels there.

**Why an extra label must exist.** Suppose $x\notin D$ is exposed for $A$ at slope $p$, with winning height $t$. There is a label $j$ through $(x,t)$ whose score somewhere else is strictly lower. Otherwise, for every label through that point, the line $t+p(z-x)$ lies strictly below its value at every other knot in its domain, by regularity. For all such labels simultaneously take the maximum of their graphs and

$$
t+\varepsilon+p(z-x).
$$

A single sufficiently small $\varepsilon>0$ works by finiteness. No other knot changes. At $x$ every tie at height $t$ moves together, with no higher value crossed. Convexity, continuity and all protected values persist. This contradicts greatestness. This argument is `ExpSweep.pin`.

The label $j$ lies outside $A$. Choose a minimizing knot $y$ for $j$ at slope $p$. Then $y\ne x$, and $j$ is the unique lowest label of $A\cup\{j\}$ defined at $y$. Its score there is strictly smaller than every old score. In particular $y$ is exposed for the enlarged set.

**The injection.** Assign every label one of three states, absent, present with bit zero, or present with bit one. A node is such an assignment together with an exposed abscissa for its present set. From each node outside $D$, choose the extension just proved. Retain every old bit and give $j$ the bit recording whether $x<y$. Map to the enlarged node at $y$.

From the image recover $j$ as the unique lowest label there, then delete it to recover the old assignment. The bit specifies the side of $y$ on which $x$ lies. Suppose two predecessors on that side were possible, and let $x'$ lie strictly between $x$ and $y$. Use the exposing slope of the farther predecessor $x$. The score of $j$ is convex along its domain and strictly lower at $y$ than at $x$. It is therefore strictly lower at $x'$ than at $x$. But an old label passes through the graph of $j$ at $x'$, contradicting the old minimum at $x$. Two different slopes in the two predecessor constructions cause no difficulty. This proves injectivity. See `ExpSweep.link_unique` and `ExpSweep.link_exists` in [ExpCharge](ExpCharge.lean).

Write $M$ for the number of nodes, $P$ for the number at protected knots and $L$ for the number with just one present label. Every image has at least two labels. Consequently

$$
M-P\le M-L,\qquad L\le P\le3^n|D|.
$$

There are two assignments for each exposed singleton knot of each label. If $b_i$ counts the exposed knots of $u_i$ alone, then

$$
2\sum_i b_i\le 3^n|D|.
$$

For a singleton we may initially have chosen a slope regular only within the label. Perturb it slightly to avoid all ties at different abscissas across the family, preserving the finitely many strict inequalities. This is `ExpSweep.lift_slope` in [ExpTotal](ExpTotal.lean). The count treats all subfamilies at once. It incurs no multiplicity for the order in which labels were added.

## 5. Erasing redundant knots

Keep the projection endpoints of each label, the $b_i$ exposed knots of its lower function, and the $c_i$ exposed knots of its negative upper function. Let $R_i$ be this union. Both functions use $R_i$.

Between consecutive retained knots $a<b$ every omitted sample lies on the chord for each function. To prove this for the lower function, convexity gives the inequality in one direction. If a sample at $t$ is strictly below the chord, take the chord slope and perturb to a regular slope keeping the score at $t$ strictly below both endpoint scores. A minimizing knot for this label must lie strictly between $a$ and $b$. For instance a minimum to the left of $a$ would place $a$ between two scores below its own, contradicting convexity. The minimum is exposed, contradicting consecutiveness. Thus linear interpolation on $R_i$ reproduces the entire interpolation on $K$ within the label's domain, including the values of omitted protected knots.

Extended chords of consecutive samples give supporting lines of the convex interpolant. Its lower test is the conjunction of the strict tests above these lines. Use the reflected test for the upper function and the two strict projection bounds. See [ExpCorners](ExpCorners.lean) and [SweepLines](SweepLines.lean). The resulting region is contained in the input region because both new convex functions majorize their original functions and their chordal interpolants majorize them in turn. The regions have compact closures after clipping.

The number of inequalities for label $i$ is at most $2+2\lvert R_i\rvert$. The two applications of the counting lemma give

$$
\sum_i(2+2\lvert R_i\rvert)\le 6n+2\sum_i(b_i+c_i)
\le 6n+2\cdot3^n|D|.
$$

Finally $m\le 2^n$, $2^n+2n+4n^2\le7\cdot2^n$ and $n\le6^n$. The middle inequality follows by checking $n\le3$ and doubling for each subsequent step. This proves Theorem 1.

A related construction keeps the same knots for all labels. The union of the singleton abscissas on one side has cardinality at most $3^n|D|$. Keeping $D$ and both unions yields a common grid and the per-label budget

$$
2+2(1+2\cdot3^n)(2^n+2n+4n^2)\le44\cdot6^n.
$$

[ExpFinal](ExpFinal.lean) gives the equivalence with a uniform table of that width, allowing padding. The smaller **total** estimate above uses individual grids. These statements concern exact codes. Preservation of the collection of all vertical codes is a stronger requirement treated separately in [Planar](Planar.md).

## 6. A lower bound for open realizations

Fix a presentation. Let $A$ consist of all its distinct affine tests $ax+by<c$, with $|A|\le s$. At a given $x$, each test with $b\ne0$ switches at the height $(c-ax)/b$. The following modes suffice to recover the entire pattern of truth values at any point.

* Use the values far below all switching heights.
* Choose a test and evaluate at its switching height.
* Choose a test and evaluate immediately above its switching height.

For the last mode, when $b<0$ in the **tested** inequality, use the weak comparison at the reference height. For $b\ge0$ keep the strict comparison. This implements a sufficiently small upward displacement for the finite list, even at coincident heights. To cover a point take the highest switching height at or below it, distinguishing equality from strict separation. Use the first mode when there is no such height. The Lean proof may include additional reference heights of zero for tests with $b=0$ under the convention of total division. They do not affect coverage.

For any fixed mode every test is constant or a strict or weak affine test on $x$. Its intersection with the other tests of a label is an interval, possibly empty, a point or unbounded. A family of $n$ intervals has at most $2n+1$ words along a line. Choose one sample for every distinct word and order these finitely many samples. At each transition some label changes. Each label can enter at most once and leave at most once. This proof allows isolated words at an endpoint. There are at most $2|A|+1$ modes, giving Theorem 2. See [ExpLower](ExpLower.lean) and [ExpSharp](ExpSharp.lean).

For the full code choose a distinct real $t_B$ for every subset $B$ of labels. The point for $B$ is $(t_B,t_B^2)$. For label $i$ impose

$$
2t_B x-y<t_B^2\qquad (i\notin B).
$$

At the point for $C$ this test is equivalent to $(t_C-t_B)^2>0$. Thus exactly the labels in $C$ occur there. No other word is possible since all subsets have already been listed. Clipping can make the realization bounded. This example and the lower bound for uniform table width are in [ExpSandwich](ExpSandwich.lean).

## 7. Formal scope and reproducibility

| Claim | Lean declaration | Source |
| --- | --- | --- |
| Injection for exposed points | `ExpSweep.link_unique` | [ExpCharge](ExpCharge.lean) |
| Simultaneous maximality | `ExpSweep.greatest`, `ExpSweep.pin` | [ExpRaise](ExpRaise.lean) |
| Interpolation, cuts and extremal pairs | `ExpSweep.compress`, `ExpSweep.cut`, `ExpSweep.brackets` | [ExpCorners](ExpCorners.lean) |
| Exactness at knots and in open gaps | `ExpSweep.protect`, `ExpSweep.sound` | [ExpTransfer](ExpTransfer.lean) |
| Uniform-width equivalence | `ExpSweep.single_exponential` | [ExpFinal](ExpFinal.lean) |
| Words on a line and in a table | `ExpLower.line_count`, `ExpLower.cap` | [ExpLower](ExpLower.lean) |
| Full code and uniform-width lower bound | `ExpLower.exists_full`, `ExpLower.exponential_sandwich` | [ExpSandwich](ExpSandwich.lean) |
| Variable grids, containment and total cost | `ExpSweep.count_sum`, `ExpSweep.contained`, `ExpSweep.total` | [ExpTotal](ExpTotal.lean) |
| Both bounds for the least total budget | `ExpLower.linear`, `ExpLower.sharp_order` | [ExpSharp](ExpSharp.lean) |
The proofs use classical choice over real-valued functions. The estimate bounds the size of an existing presentation. It gives no bit bound on coordinates or running-time estimate for finding one. The [verification instructions](README.md) distinguish archive checks, compilation, individual module replay and [joint kernel replay](ProjectReplay.log). The proof files and this exposition were developed with AI assistance. Mathematical priority and independent peer review are separate questions.

### Reference

Boris Bukh and R. Amzi Jeffs, *Planar Convex Codes Are Decidable*, SIAM Journal on Discrete Mathematics 37(2) (2023). [Published article](https://doi.org/10.1137/22M1511187) · [Preprint](https://arxiv.org/abs/2207.06290).
