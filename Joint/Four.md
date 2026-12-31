# Counting outside witness words in planar convex codes

[Main theorem](FourBound.lean) · [Counting argument](FourCount.lean) · [Closed lower bound](ClosedOrder.lean) · [Earlier open construction](Exponential.md)

## 1. Result

We consider finite codes on $n$ labels containing the empty word. The code of a family of planar sets consists of the **exact** sets of labels present at points of the plane. In the open model all sets are open and convex. In the closed model all are closed and convex. The input sets may be unbounded. We require the polygonal output to be bounded, allowing empty regions in either model and segments and points in the closed model.

Write $S_o(n)$ and $S_c(n)$ for the least universal budgets for the two models. A budget is the **sum** over the labels of the numbers of affine inequalities defining their regions. The inequalities are strict for $S_o$ and weak for $S_c$. Constraints on two different labels are charged twice.

**Theorem.** For either $S=S_o$ or $S=S_c$,

$$
2^n\le (2S(n)+1)(2n+1),\qquad S(n)\le34n\,4^n.
$$

More precisely, put

$$
P(n)=6n+2\cdot3^n(2n+4n^2)+6n\,4^n.
$$

The open budget is at most $P(n)$ and the closed budget is at most $P(n)+2n$. In both cases one can take the new region of each label inside its old region. For the open model the formal containment statement is given for bounded inputs. The clipping argument below extends it to arbitrary inputs with the empty word.

[`Four.two_models`](FourBound.lean) establishes both integer bounds. In particular,

$$
2\le \liminf_{n\to\infty} S(n)^{1/n}
\le \limsup_{n\to\infty} S(n)^{1/n}\le4.
$$

The displayed asymptotic statement follows by taking roots. The estimates do not establish that the limit exists or that its value is two.

### Background

Bukh and Jeffs gave bounds of $6^n n!$ total vertices in the closed case and $4\cdot6^n(n+1)!$ in the open case. They asked whether factorial growth was necessary. See [Theorem 1](https://arxiv.org/pdf/2207.06290#page=2), [Sharpness](https://arxiv.org/pdf/2207.06290#page=3) and the [published article](https://doi.org/10.1137/22M1511187). The present argument gives single exponential upper bounds for both models. The comparison to polygon vertices uses the elementary translation at the end of Section 6. A special case with one maximal word already has a planar construction in [Curto et al., Lemma 2.5](https://arxiv.org/pdf/1508.00150#page=7). Our bounds allow arbitrary collections of maximal words.

The [earlier argument](Exponential.md) in this repository gave an open upper bound of $20\cdot6^n$. It fixed every sampled boundary at each word witness. Counting painted subfamilies at these sites then cost a factor $3^n$ times the number of words. We replace the fixed values by one common upper constraint for the labels in each word, separately on the two sides of the vertical slice. A node stopped by this constraint has at most one present label from the word. This exclusion changes the counting base.

## 2. Preparing the finite problem

Choose one witness $z_W=(x_W,y_W)$ for each word $W$. Intersect all regions with a common large open ball or closed ball as appropriate, containing the witnesses. This preserves all words. The only contribution from outside the ball is the empty word. For bounded open inputs one may skip clipping.

A nonempty compact convex set has a projection interval $I_i=[\ell_i,r_i]$. Its section at $x\in I_i$ is

$$
f_i(x)\le y\le-g_i(x),
$$

where both functions are continuous and convex on $I_i$. The functions are the section minima of $y$ and $-y$. Convexity follows by interpolation. Compactness gives lower semicontinuity and convexity gives the remaining continuity at both ends. This description includes singleton projection intervals. Use an inverted interval for an empty closed set. For an open convex set take the functions from its closure and use strict comparisons on the projection and heights. An empty open set can have a singleton projection with the strict projection test.

Use a finite knot set $K$ containing all projection endpoints and witness abscissas. For every gap $a<b$ of consecutive knots there is an ordering $(c,d)$ of its ends such that $d$ is not a projection endpoint and the strict comparisons of live heights $f_i,-g_i$ at $c$ persist at $d$. A label is live if $\ell_i<b$ and $a<r_i$. It then has both $a,b$ in its closed domain. This subdivision exists because sufficiently short one-sided intervals at any point preserve strict comparisons there and can avoid every other point of a given finite set. Use the finite walk argument of [SweepAxis](SweepAxis.lean). The extra condition on $d$ in [ClosedAxis](ClosedAxis.lean) excludes labels supported only at an endpoint.

On an open gap the order of all linearly interpolated heights agrees with the order at $d$, including equalities. Thus every cut of the interpolated list can be reproduced at $d$. This observation works with strict and weak cuts. At a knot use the exact projection and height tests.

Protect the projection endpoints and, for every ordered pair $i,j$, the first and last common-domain knots satisfying each of the two tests

$$
f_i+g_j<0,\qquad f_i+g_j\le0.
$$

Skip a test with no successes. The resulting set $D$ has size at most $2n+4n^2$. The knots $x_W$ belong to $K$ and need not be in $D$.

## 3. One cap per word on each side

For nonempty $W$ put
$$
b_W=\max_{i\in W} f_i(x_W),\qquad
c_W=\max_{i\in W} g_i(x_W).
$$
The empty word imposes no constraints. Replace $f$ by the greatest family $u$ of continuous convex functions on the same domains with the following properties.

1. Each $u_i$ majorizes $f_i$ and agrees with it on $D$ in its domain.
2. At common knots, $f_i\le f_j$ implies $u_i\le u_j$.
3. For every $i\in W$ one has $u_i(x_W)\le b_W$.

The original family is admissible. The pointwise supremum is finite on each domain by the fixed endpoint values. It preserves all three requirements and convexity. For continuity, any strict lower bound on the supremum at a point is beaten by one continuous candidate there and hence nearby. Upper semicontinuity follows by convex interpolation on a closed interval. Apply the same construction to $g$ to obtain $v$ with caps $c_W$. This is `Four.maximum` together with `Four.capbook`.

At a protected pair of extremes, $u_i+v_j$ agrees with $f_i+g_j$. Convexity of the sum preserves the tested comparison between the extremes, and majorization gives the converse. Thus both cross tests survive at every common knot. On an open gap the old interpolated weak order gives the same weak comparisons at both ends. A strict interpolated overlap has weak overlap at both ends and strict overlap at least at one. This proves the corresponding preservation properties there.

Each witness keeps all labels in its word by the two caps, since $b_W<y_W$ and $c_W<-y_W$ in the open case, with weak inequalities in the closed case. A label absent there cannot enter because the regions shrink.

## 4. No extra words at a boundary

The open cut lemma is proved in [ExpCorners](ExpCorners.lean). Here is the weak version needed for closed sets. Work at a knot on the labels whose closed projections contain it, or at an interior point of a gap on the live labels. Use $f,g,u,v$ for the corresponding lists of heights, interpolated when appropriate.

For every $y$ there is a $z$ for which
$$
u_i\le y\iff f_i\le z,\qquad v_i\le-y\iff g_i\le-z
$$
for all these labels. Suppose some $f_j\le y<u_j$. Choose $l$ minimizing $f_l$ among the indices with $y<u_l$. Then $f_l\le y$. Choose $z$ immediately **below** $f_l$, sufficiently close for all the following finite comparisons. Every $u_i\le y$ gives $f_i<f_l$ by order preservation, and all $u_i>y$ give $f_i\ge f_l$ by minimality. This gives the first equivalence. If $v_i\le-y$, then $g_i\le-y<-z$. If $v_i>-y$, then $u_l+v_i>0$, whence $f_l+g_i>0$ by the weak cross test. Thus $-g_i<f_l$, and $z$ can be chosen above $-g_i$. This gives the second equivalence. Apply the reflected argument if the other list requires adjustment. Otherwise take $z=y$.

The small displacement is essential. Choosing $z=f_l$ could include the very label we need to exclude. The argument is `CompactSweep.close_cut`. With Section 2 it shows that each output word already occurs in the input, without any assumption of general position. The proof handles closed labels that appear on one vertical line only. See `CompactSweep.correct` in [ClosedTotal](ClosedTotal.lean).

## 5. Counting with four states

Work first with $u$. For each label sample its graph on $K$ within its domain. A slope $p$ is regular if the scores $u_i(x)-px$ never tie at distinct sample abscissas across the family. Only finitely many slopes are excluded.

A painted subfamily assigns each label one of three states, either absent or present with a bit in $\{0,1\}$. The present labels form its support $A$. At an abscissa $x$ we count a node for this painting if both conditions hold.

* Some regular slope has its minimum over the sampled graphs of $A$ at $x$.
* Among labels of $A$ defined at $x$, there is a unique lowest one, denoted $i$.

Call the node **funded** if $x\in D$, or if there is an indexed word $W$ with $x=x_W$ and $|A\cap W|\le1$. Allowing unused indices in this count only increases the estimate.

### 5.1. Why an unfunded node extends

Fix an exposing slope $p$ and put $t=u_i(x)$. All labels through $(x,t)$ are considered, even those outside $A$. If $x=x_W$ and the cap is tight at a label through this point, then $b_W=t$. All labels of $W$ are defined at $x$ and have value at most $t$. By uniqueness of the lowest label of $A$ there, $A\cap W\subseteq\{i\}$. This would fund the node.

Consequently every cap affecting a tied label there has slack. Suppose no tied label has lower score anywhere else. For every tied label replace its function by the maximum of itself and the affine function
$$
z\longmapsto t+\varepsilon+p(z-x).
$$
At all other knots in its domain the line with $\varepsilon=0$ is strictly below the graph by regularity. Finiteness permits one positive $\varepsilon$ small enough for every such comparison, every applicable cap with slack, and every strictly higher value at $x$. All ties at $x$ move together. This contradicts maximality. See `Four.advance`.

We therefore have a label $j$ tied at $(x,t)$ and a minimizing abscissa $y$ for its score with
$$
u_j(y)-py<t-px.
$$
The label $j$ is outside $A$. At $y$ it is the unique lowest label of $A\cup\{j\}$ defined there. The enlarged painting keeps all old bits and gives $j$ the bit $[x<y]$. This produces another counted node, now with at least two labels.

### 5.2. Recovering the source

Choose one extension per unfunded node. The image identifies $j$ as its unique lowest label. Read the bit on $j$ to determine which side of $y$ contains $x$, then delete $j$ to recover the source painting. If two distinct sources on this side were possible, let $x'$ lie between the farther one $x$ and $y$. Use the slope of the farther source. By convexity the score of $j$ at $x'$ is strictly lower than at $x$. But the other source has a label of $A$ through the graph of $j$ at $x'$. This contradicts minimality at $x$. The two sources need not use the same slope. This is the injection in [ExpCharge](ExpCharge.lean), applied to the restricted node set.

Let $M$ be the number of nodes, $L$ the number with singleton support and $P$ the number funded. Every unfunded node maps injectively to a node with at least two labels, so $M-P\le M-L$ and hence $L\le P$.

### 5.3. Counting the funded nodes

There are at most $3^n|D|$ nodes on $D$. For any remaining funded node choose a word $W$ witnessing funding. Choose an exceptional label $j$ so that $A\cap W\subseteq\{j\}$. There is a label to choose since a node has nonempty support. Save $j$ and its original painting state in $3n$ ways. Store one of four symbols at every label.

| Symbol | Meaning |
| --- | --- |
| 0 | In $W$ |
| 1 | Outside $W$ and absent |
| 2 | Outside $W$ and present with bit zero |
| 3 | Outside $W$ and present with bit one |

The zero symbols give $W$ and hence $x_W$. Set labels of $W$ to absent, decode all other symbols, then restore the saved state at $j$. This recovers the entire node. There are at most $3n4^n$ possible records. This is `Four.funds` in [FourCount](FourCount.lean).

Let $b_i$ count the exposed sample abscissas of the single lower graph of label $i$. Each such abscissa gives two singleton nodes. A slope regular only for one graph may be perturbed to a globally regular slope while preserving the finitely many strict comparisons. We obtain
$$
2\sum_i b_i\le3^n|D|+3n4^n.
$$
This is `Four.aggregate`. The same proof applies to the negative upper graphs, whose counts we denote by $c_i$.

## 6. From knots to inequalities

For label $i$ retain its two projection endpoints and its exposed abscissas on either graph. Write $R_i$ for this set. Every omitted sample on either graph lies on the chord of the neighboring retained abscissas. Indeed, if a sample were strictly below that chord, perturb the chord slope to a regular one keeping this sample's score below both endpoint scores. A minimum of the score must lie strictly between the endpoints by convexity. This would give a retained abscissa in the gap. Thus even a deleted witness abscissa has exactly its intended interpolated values. See `ExpSweep.straight` and `ExpSweep.compress` in [ExpCorners](ExpCorners.lean).

Extend each chord to a line and intersect the corresponding half-planes with the two projection bounds. The maximum of the extended lower chords on the interval equals the convex interpolant. The same holds for the negative upper function. The open construction costs at most $2+2|R_i|$ tests. The closed construction uses two additional tests for a singleton projection, where there is no chord and both vertical bounds must still be imposed. These two tests may be trivial otherwise. [ClosedWalls](ClosedWalls.lean) treats endpoint samples and the case of a vertical segment explicitly.

Since $|R_i|\le2+b_i+c_i$, the open cost is at most $6n+2\cdot3^n|D|+6n4^n$. The closed cost is at most this quantity plus $2n$. For $n\ge0$, $n3^n\le2\cdot4^n$ by checking the first four values and inducting from $n=3$. Substitution gives the common bound $34n4^n$. Both bounds are zero when $n=0$.

For nonempty bounded polygon interiors, discard trivial constants and close the inequalities. Interpolating toward a strictly feasible point shows that the weak intersection is the closure. Each side of the polygon is supported by one defining line, and a line contributes at most one side after collinear pieces are merged. The same side count applies to a full-dimensional closed polygon. A bounded segment has two vertices and needs at least two half-planes. A point has one vertex and requires at least one constraint. Empty regions contribute no vertices. Thus the same upper bounds hold for the sum of polygon vertex counts. The formal size metric counts inequalities. This paragraph explains the geometric translation.

## 7. Lower bounds and formal scope

The [open lower bound](ExpSharp.lean) counts at most $(2s+1)(2n+1)$ exact words for $s$ inequalities in total. A vertical sweep has a mode below all heights and two modes per defining line, at the height and immediately above. In each fixed mode each label is an interval in the horizontal coordinate and the intervals give at most $2n+1$ words. The [full code construction](ExpSandwich.lean) takes a distinct point $(t,t^2)$ for each word and uses strict tangent tests at the words to be excluded from each label.

For the closed lower bound we only need the full code. Fix a witness of each of its $2^n$ words in an open presentation. Move every right-hand side inward by the same sufficiently small positive constant and replace strict comparisons by weak ones. At these finitely many witnesses every test retains its truth value. The full code cannot acquire an unwanted word. Conversely, given a closed presentation of the full code, move the constants slightly outward and use strict tests. Again each chosen witness survives and the number of tests does not increase. Apply the open count. These operations are justified for the full code only. No general equivalence of the open and closed models follows. See [ClosedOrder](ClosedOrder.lean).

| Lean declaration | Result |
| --- | --- |
| [`CompactSweep.subdivide`](ClosedAxis.lean) | Finite sweep avoiding endpoint contamination |
| [`CompactSweep.represent`](ClosedWalls.lean) | Weak affine presentation including degenerate cases |
| [`CompactSweep.correct`](ClosedTotal.lean) | Exact transfer at samples and on gaps |
| [`CompactSweep.closed_order`](ClosedOrder.lean) | Closed lower bound and the preliminary base-six estimate |
| [`Four.advance` and `Four.aggregate`](FourCount.lean) | Cap constraints and four-symbol encoding |
| [`Four.open_bound` and `Four.closed_bound`](FourBound.lean) | Total budgets for both models |
| [`Four.two_models`](FourBound.lean) | Both least universal budgets in one theorem |

The Lean proofs count exact words over the whole plane and use classical choice over real-valued functions. They do not bound coordinate bit complexity. The [verification instructions](README.md) explain the difference between archive integrity, strict compilation, individual replay and the [combined kernel replay](ProjectReplay.log). This manuscript and its Lean files were developed with AI assistance. No claim of independent peer review is made.
