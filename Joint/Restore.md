# Restoring witness orders after compressing planar convex codes

[Main theorems](RestoreBound.lean) · [Sampling](RestoreData.lean) · [Convex extension](RestoreLines.lean) · [Local counting and witness transfer](RestoreBands.lean) · [Grid construction](RestoreGrid.lean)

## 1. Result and scope

A code records the exact sets of labels present at points of the plane. Let $n$ be the number of labels, $m$ the number of words and $d$ the maximum number of labels in a word. The empty word is included. A polygonal realization uses an intersection of affine half-planes for each region, strict for open convex sets and weak for closed convex sets. The cost is the sum of the numbers of inequalities over all labels. We require bounded output. The closed model allows segments and singletons, and both models allow empty sets.

**Theorem 1.** In either planar convex model, a realizable code has a realization in the same model of total cost at most

$$
n\big[8+12m+12(2n+4n^2)(2+3^d)\big].
$$

For an input realization with compact closures the new regions can be taken inside the corresponding old regions. Unbounded inputs can first be clipped with a common open or closed ball containing the chosen word witnesses in its interior. Clipping can only add the empty word, which already occurs.

**Corollary 2.** Let $S_o(n)$ and $S_c(n)$ denote the respective least universal total budgets. For either function $S$,

$$
2^n\le (2S(n)+1)(2n+1),\qquad S(n)\le236n^3\,3^n.
$$

The lower bound is recalled from [the earlier paper](Four.md#7-lower-bounds-and-formal-scope). Thus the lower and upper exponential rates lie between 2 and 3. This argument does not identify the optimal base or prove the existence of a limiting rate.

**Corollary 3.** If $r$ is a nonnegative integer-valued function with $r(n)=o(n)$, then all codes satisfying $3^d\le 2^{n+r(n)}$ admit a common upper bound $2^{n+o(n)}$ whenever realizable in the specified model. In particular one can take $r=0$ when $100d\le63n$. The Lean statement [Restore.sublinear_exponent](RestoreBound.lean) chooses a single error function before quantifying over the codes.

For context, Bukh and Jeffs proved a factorial upper bound for the total number of polygon vertices and discussed whether factorial growth was needed. See [Theorem 1](https://arxiv.org/pdf/2207.06290#page=2), [Sharpness](https://arxiv.org/pdf/2207.06290#page=3) and the [published paper](https://doi.org/10.1137/22M1511187). A bound on total inequalities implies the same upper bound on total vertices by the elementary planar argument in [Section 6 of our earlier paper](Four.md#6-from-knots-to-inequalities). The formal metric here counts inequalities.

## 2. Why separate the witnesses?

Our [previous local argument](Width.md) kept the chosen witness of every word fixed while simplifying the boundaries. At a point obstructed by a witness it could be necessary to record both the witness word and a colored subfamily, leading to a factor $4^d$.

Here we perform two operations in succession.

1. Raise the sampled boundaries without constraining witness heights. The preliminary count uses three states per local label. A word can disappear at this stage.
2. Restore the complete order of the old heights at each selected witness abscissa. A witness may move vertically. We bound the new corners by the old ones, the marked abscissas and their immediate neighbors.

The second operation is essential for the additive term $12nm$. It applies to finite families of convex functions independently of the planar interpretation.

## 3. The preliminary family

We summarize the input from the [finite sweep](Four.md#2-preparing-the-finite-problem). On the projection interval $I_i=[\ell_i,r_i]$ the two functions $f_i$ and $g_i$ are continuous and convex. The vertical membership test is $f_i(x)<y<-g_i(x)$ on the open projection, or $f_i(x)\le y\le-g_i(x)$ on the closed projection. We take the actual projection endpoints as in [Width.open_strip and Width.closed_strip](WidthDepth.lean).

Choose a finite ordered set $K$ of knots containing all projection endpoints and a set $T$ of marked abscissas, one chosen for each word, so $|T|\le m$. The sweep includes extra knots so that on each gap the order of the interpolated heights can be read at one endpoint without introducing spurious active labels. In the closed case this accounts for regions supported at a single abscissa.

Protect just the projection endpoints and the first and last common-domain knots satisfying each of $f_i+g_j<0$ and $f_i+g_j\le0$ for each ordered pair with successes. The resulting set $D$ has cardinality at most $k=2n+4n^2$.

Raise $f$ to its greatest admissible family $u$. Each member is convex and continuous, majorizes its old values, agrees at protected knots, and preserves all weak comparisons within the family at common knots. Do the same for $g$. Existence and the extension step follow from [ExpSweep.greatest and ExpSweep.pin](ExpRaise.lean). At any common knot the two cross tests are unchanged. This is because each old success is bracketed by protected successes, the sum is convex, and majorization gives the converse.

For a single label $i$ write $B_i$ for the exposed sample abscissas of its preliminary lower graph. Exposure means that a generic slope $p$ makes $x$ the minimizer of $u_i(z)-pz$ over its sampled domain. We claim

$$
|B_i|\le k(1+3^d).
$$

Here are the details. Between two consecutive protected abscissas, the active labels and the rows

$$
R_i=\{j\text{ active}: f_i+g_j\triangleleft 0\}
$$

are constant on the interior knots, with $\triangleleft$ equal to $<$ or $\le$ as appropriate. If $u_i=u_j$ there, then $R_i=R_j$. The class $A$ of active labels with the same row as $i$ has cardinality at most $d$. In fact each label lies in its own row, so every lower height of $A$ passes the corresponding test with every negative upper height in $A$. A single cut contains them all. See [WidthRows](WidthRows.lean) and [Restore.bands_from_depth](RestoreBands.lean).

Within this gap count exposed sample abscissas of painted subfamilies of $A$ having a unique lowest supported label at the abscissa. Each label is absent or present with one bit. At an interior node there is always a tied label outside the support descending strictly in the exposing direction, since only $D$ is protected. It belongs to $A$. Add it to the support and move to its minimizing sample, clipping the move at a gap endpoint if necessary. Convexity preserves the strict descent. The new label is uniquely lowest at the destination. Give it a bit specifying the side of the source.

The map is injective. After recovering the added label, two different sources on the same side are impossible. The score of the added label at the nearer source would be strictly below the score at the farther source, using the farther source's slope and convexity. At the nearer source a member of the old support shares that height. This contradicts exposure at the farther source.

All images are nonsingleton interior nodes or endpoint records. Cancelling the nonsingleton nodes bounds the number of singleton nodes by $2\cdot3^d$. Both choices of the singleton bit are available, giving at most $3^d$ exposed abscissas of a given graph in the gap. There are at most $k$ gaps and $k$ protected abscissas. This proves the claim for either side. The count in [Restore.free_slab](RestoreBands.lean) only uses a bound on the equal-row class. The maximum word size supplies a sufficient bound.

## 4. Perturbing the samples

Work with one side. The following construction is [Restore.samples](RestoreData.lean). For a function $q$ and $a<x<b$, put

$$
J(q;a,x,b)=(b-x)q(a)+(x-a)q(b)-(b-a)q(x).
$$

Sample convexity means $J\ge0$ for all eligible triples. Put

$$
H(x)=\sum_{t\in T}|x-t|-C,
$$

where $C$ makes $H<0$ on $K$. This convex function has $J>0$ when $x\in T$ and is affine on intervals with no mark in their interior.

Choose a common $\delta>0$ sufficiently small that the sampled functions

$$
K_i(x)=H(x)+\delta\,\mathbf 1_{x\in T}\exp(f_i(x))
$$

are negative and sample convex. Indeed, when $x\notin T$ the added term vanishes in the middle and is nonnegative at the outer samples. When $x\in T$, strict positivity of $J(H;a,x,b)$ persists for all sufficiently small $\delta$. There are finitely many comparisons.

Call a sample **fixed** if $f_i(x)=u_i(x)$, and **free** otherwise. Define

$$
Z_i(x)=
\begin{cases}
0 &\text{at fixed samples},\\
K_i(x)&\text{at free samples},
\end{cases}
\qquad w_i(x)=u_i(x)+\varepsilon Z_i(x).
$$

For a sufficiently small common $\varepsilon>0$, the following properties hold.

**Bounds and orders.** We have $f_i\le w_i\le u_i$ and all protected values remain fixed. Strict comparisons between different preliminary heights persist. In a group tied at one preliminary height, all fixed labels remain there and every free label moves down. Each free label had a strictly smaller original height than any fixed one in that group. Among the free labels the shift is common off $T$. On $T$ its order is exactly the old order because the exponential is strictly increasing. Thus every old weak comparison survives everywhere, and on $T$ all old strict comparisons survive as well.

**Convexity.** For triples with $J(u_i)>0$ use finite slack. Suppose $J(u_i)=0$. If the middle sample is fixed, then convexity of $f_i$ and $f_i\le u_i$ force equality at both ends, since both end coefficients are strictly positive. In this case all three shifts vanish. If the middle sample is free, then $Z_i(x)=K_i(x)$ while at the two ends $Z_i\ge K_i$. Thus $J(Z_i)\ge J(K_i)\ge0$. This proves sample convexity for all triples.

## 5. Extending the values and counting new corners

For a label take the maximum of its original function and the lines through consecutive perturbed samples in its domain. Sample convexity implies that each such line is below or equal to the other sampled values. The maximum is continuous and convex and attains every prescribed sample value. For a singleton domain the only value was already protected. This gives an admissible continuous family. Write $w$ also for this extension. See [Restore.extend_samples](RestoreLines.lean).

For label $i$ mark the set $E_i=D\cup T\cup B_i$. Enlarge it by including the nearest sample on each side of each mark whenever available. The result has size at most $3|E_i|$. We claim it contains every exposed sample of the new graph.

Take $x$ outside the enlargement, with immediate neighbors $a,b$ in $K$. If $x$ belongs to the projection interval then both neighbors exist in that interval because its endpoints are protected. The three knots are outside $E_i$. At each of them the preliminary graph is straight across the respective adjacent triple. This follows by removing that knot from the grid and applying [ExpSweep.straight](ExpCorners.lean).

If $x$ is fixed, the argument of Section 4 forces both neighbors to be fixed. If $x$ is free, neither neighbor is fixed. Indeed a fixed neighbor, itself outside $E_i$, has a straight adjacent triple and would force $x$ to be fixed. Consequently on $a,x,b$ the shift is either zero throughout or given throughout by $H$. In the latter case $H$ is affine across the triple. Thus $J(w_i;a,x,b)=0$, precluding exposure at $x$. This is [Restore.stays_flat and Restore.corner_cover](RestoreLines.lean).

The resulting bound on the number of exposed samples for a single graph is

$$
3\big[k+m+k(1+3^d)\big].
$$

## 6. Exact transfer and the total cost

Apply the construction independently on both sides. Both cross tests are preserved at common knots by the same bracketing argument, as the new functions are admissible. The ordinary and closed sweep lemmas [ExpSweep.sound](ExpTransfer.lean) and [CompactSweep.correct](ClosedTotal.lean) show that no new word appears.

At each marked abscissa, all comparisons among the lower and upper heights in their closed domains are exact. Within a family this follows from Section 4. Between the two families it follows from preservation of both strict and weak cross tests, including equality. Transport the old witness height to a cut of the new finite ordered list, taking the matching level in case of equality. Both strict and weak membership are preserved at this cut. This proves that every original word still occurs. The supporting declarations are [Restore.tip_order and Restore.transfer](RestoreBands.lean).

For each label keep the projection endpoints and the exposed abscissas on the two graphs. As in [the previous compression argument](Four.md#6-from-knots-to-inequalities), every omitted sample is interpolated exactly. The construction costs at most eight tests per label plus twice the number of retained exposed abscissas from both sides. The two extra tests in the closed model handle vertical segments. Substitution gives Theorem 1.

For $n\ge1$ we have $k\le6n^2$. If $m\le z$ and $3^d\le z$ then the displayed cost is at most $236n^3z$. Take $z=3^n$ using $m\le2^n$ and $d\le n$, or $z=2^{n+r(n)}$ under the assumption of Corollary 3. For $n=0$ the cost is zero. The explicit exponent overhead for positive $n$ is $r(n)+12+4\lfloor\log_2 n\rfloor$, sublinear by [Width.extra_small](WidthDepth.lean). Finally $3^{63}\le2^{100}$ proves the stated 63 percent case with integer arithmetic.

## 7. Formal statements

| Lean declaration | Result |
| --- | --- |
| [Restore.samples](RestoreData.lean) | A single pair of perturbation scales works for an entire finite family |
| [Restore.corner_cover](RestoreLines.lean) | Old corners, marks and adjacent samples cover every new corner |
| [Restore.primitive_count](RestoreBands.lean) | A preliminary count using only the sizes of the equal-row classes |
| [Restore.construct](RestoreGrid.lean) | One construction for both models with an additive witness term |
| [Restore.via_overlap](RestoreBound.lean) | Theorem 1 in terms of the code |
| [Restore.least_budgets](RestoreBound.lean) | Both universal upper bounds |
| [Restore.sublinear_exponent and Restore.ratio_63](RestoreBound.lean) | Corollary 3 and the explicit depth range |

The proof uses real coefficients and classical choice. It provides no bit-complexity estimate. The [verification guide](README.md) distinguishes source builds, archive checks and [sequential kernel replay](ProjectReplay.log). The notes and Lean development were prepared with AI assistance. No priority or peer-review claim is made.
