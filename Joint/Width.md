# Local overlap and the size of planar convex codes

[Main theorems](WidthDepth.lean) · [Geometric reduction](WidthGrid.lean) · [Local counting](WidthRows.lean) · [Extension of a painted subfamily](WidthCharge.lean) · [Earlier bound](Four.md)

## 1. Result

The code of $n$ labeled sets in the plane records the exact set of labels at each point. We assume that the empty word occurs. The **depth** is the maximum cardinality of a word. Thus a depth bound depends only on the code. It applies in every realization.

We count the total number of affine inequalities used to present all regions, charging a constraint on two labels twice. In the open convex model the inequalities are strict. In the closed convex model they are weak. We require bounded output and allow empty regions, points and segments as appropriate.

**Theorem 1.** Suppose every word has size at most $d$. Whenever the code is realizable in one of these two models, it has a polygonal realization in that model with total cost at most

$$
n\left[8+12(2n+4n^2)(d+1)\right]4^d.
$$

The assertion holds separately for each model. The selected polygonal regions can be taken inside the original regions. The formal open containment theorem assumes compact closures, which can first be arranged by clipping with a common ball through whose interior all chosen witnesses pass.

In particular the bound is cubic in $n$ for each fixed $d$. In the range $2d\le n+r$ with $r\ge 0$ integral one obtains the uniform bound

$$
2^{n+r+12+4\lfloor\log_2 n\rfloor}
$$

for $n\ge 1$. The zero-label case has cost zero. Thus $2d\le n+o(n)$ suffices for a $2^{n+o(n)}$ bound. Both the finite inequality and the sublinear error are formalized, including the quantifiers over codes.

The estimate depends on depth. At large depth one may still use the [bound of $34n4^n$](Four.md). This argument leaves open the universal base-two upper bound. It gives no matching exponential lower bound for the class of codes of depth at most $n/2$. The full code used for the general lower bound has depth $n$.

## 2. Stable rows

We use the [finite planar sweep](Four.md#2-preparing-the-finite-problem) and recall the data needed here. Choose one witness $z_W=(x_W,y_W)$ per word and clip the input if necessary. Label $i$ has projection endpoints $\ell_i,r_i$ and two continuous convex functions $f_i,g_i$ on the interval $I_i=[\ell_i,r_i]$. Its slice is given by $f_i<y<-g_i$ on the open projection interval, or by $f_i\le y\le-g_i$ on the closed interval. We take the actual projection endpoints. The open projection of a nonempty bounded open convex region is the interior of the projection of its closure. In the closed case the projection of the compact region is already closed. Empty regions are represented separately.

Let $K$ be the finite knot set of the sweep, containing the endpoints and all witness abscissas. The protected set $D\subseteq K$ comprises all endpoints and, for every ordered pair $i,j$, the first and last common-domain successes at knots of each of the tests $f_i+g_j<0$ and $f_i+g_j\le 0$. Empty success sets add nothing. Write $k=2n+4n^2$, so $|D|\le k$.

Fix a gap $(a,b)$ between consecutive elements of $D$. Every label whose closed domain meets this open gap contains $[a,b]$ in its domain. Call these labels active. They have genuine nonempty sections at every interior abscissa. In the following formulas $\triangleleft$ denotes $<$ in the open model and $\le$ in the closed model.

For an active label define its row at an interior knot $x$ by

$$
R_i=\{j\text{ active}: f_i(x)+g_j(x)\triangleleft 0\}.
$$

This row is the same at every interior knot of the gap. A success at one such knot is bracketed by successes in $D$. The extremes must enclose the whole gap. The sum is convex, so the test succeeds throughout. In particular $i\in R_i$.

As in the [four-state argument](Four.md#3-one-cap-per-word-on-each-side), raise the lower and negative upper graphs independently to the greatest admissible families $u,v$. They majorize the originals, fix protected values and preserve weak comparisons within each family at common knots. For each nonempty word $W$ put

$$
b_W=\max_{j\in W} f_j(x_W).
$$

Impose $u_j(x_W)\le b_W$ for $j\in W$, and impose the reflected constraints on $v$. These requirements retain all witnesses. Bracketing and convexity preserve both cross tests in the forward direction. Majorization gives the reverse direction. In particular

$$
u_j(x)\le u_i(x)\quad\Longrightarrow\quad R_i\subseteq R_j.
$$

This implication only uses comparisons at a common knot.

## 3. A common point for all labels charged together

Fix an active $i$ and an interior knot. Consider two sets of active labels,

$$
A_i=\{j:R_j=R_i\},\qquad
C_i=\{j\in R_i:R_i\subseteq R_j\}.
$$

The following facts make the count local.

* We have $i\in A_i\subseteq C_i$. At every interior knot, any label tied in the raised lower family with a member of $A_i$ also belongs to $A_i$.
* All labels in $C_i$ occur together at a single point. For $j,m\in C_i$ we have $m\in R_i\subseteq R_j$, hence $f_j(x)+g_m(x)\triangleleft 0$. Choose the largest of the lower heights in $C_i$. In the closed model use this height. In the open model increase it slightly, keeping it below every upper height in the finite family. Thus $C_i$ lies in an actual word and $|C_i|\le d$.
* If $j\in A_i$, $x=x_W$ is interior and $u_j(x)=b_W$, then $W\subseteq C_i$. Indeed, for each $m\in W$ the witness gives $b_W+g_m(x)\triangleleft 0$. As $f_j(x)\le u_j(x)=b_W$, this puts $m$ in $R_j=R_i$. Also $u_m(x)\le b_W=u_j(x)$, so $R_i\subseteq R_m$. The argument does not require $j\in W$.

The last point is important. Bounding only the number of labels tied at a given point would not control the information needed to identify a witness word.

## 4. Counting within one gap

For a slope $p$ the score of label $j$ at $x$ is $u_j(x)-px$. Exclude the finitely many slopes giving equal scores at different sample abscissas. A painting has a support $E\subseteq A_i$ with one bit on each member. A node consists of the painting and an interior knot $x$ exposed by some remaining slope over all samples of the support, with a unique lowest supported label $j$ at $x$.

In the gap a node can stop if $x=x_W$, $u_j(x)=b_W$ and $E\cap W\subseteq\{j\}$. Otherwise there is a label $m$ tied at $x$ with a strictly smaller score somewhere else. To see this, a tight cap on any tied label forces the stated stopping condition by uniqueness of the lowest supported label. If no tied label descends, all their values can be increased slightly at $x$ by taking maxima with a parallel translate of the exposing line. This is the finite slack argument in [Section 5.1 of the previous paper](Four.md#51-why-an-unfunded-node-extends).

The descending label belongs to $A_i$ and lies outside $E$. Find a sample $y$ minimizing its score. If $y$ lies outside $(a,b)$, replace $y$ by the endpoint of the gap on that side. The endpoint is in its domain, and convexity gives a strict decrease even after this replacement. Add $m$ to the painting with bit $[x<y]$. At $y$ it is uniquely lowest among supported labels. We have produced either a new interior node with nonsingleton support or an endpoint record.

The map is injective. The new lowest label identifies the added member, and its bit specifies the side. For two different source abscissas on that side, use the exposing slope of the farther source. Convexity along the added label forces its score at the nearer source strictly below the score at the farther one. The added label was tied there with a member of the old support, a contradiction. This reasoning also covers endpoint records, where no exposure assumption is needed.

Consequently the number of interior singleton nodes is bounded by the number of stopping nodes plus the number of endpoint records. Each endpoint record costs one of two endpoints and a painting on $C_i$, giving at most $2\cdot3^d$. For a stopping node both $E$ and $W$ are subsets of $C_i$. Record $j$ and its state, and at every member of $C_i$ use one symbol for membership in $W$ or one of the three painting states outside $W$. Restore the exceptional state at $j$. This recovers the entire painting and the word, hence its chosen abscissa. There are at most $3d\,4^d$ records.

Each exposed sample of graph $i$ gives at least one singleton node. A slope regular for a single graph may be perturbed to a globally regular one while retaining all finitely many strict comparisons. This proves a bound per label and per gap of

$$
L(d)=3d\,4^d+2\cdot3^d.
$$

Apply the same argument to the reflected family of negative upper graphs.

## 5. From local counts to a uniform exponent

Each gap is determined by its left endpoint. For each label and each side the number of exposed abscissas is therefore at most $k(1+L(d))$, including protected knots. Retain both projection endpoints and the exposed sample abscissas from both sides. The [compression argument](Four.md#6-from-knots-to-inequalities) keeps every interpolated value required for exact transfer and uses at most

$$
n[8+4k(1+L(d))]
$$

inequalities in either model. This includes the two extra tests for a closed vertical segment. As $1+L(d)\le3(d+1)4^d$, Theorem 1 follows.

For the uniform exponent one may replace $d$ by $\min(d,n)$. For $n\ge 1$ the polynomial factor is at most $256n^4$. Since $n<2^{1+\lfloor\log_2 n\rfloor}$, this costs at most $12+4\lfloor\log_2 n\rfloor$ additional bits. Write $m=\lfloor\log_2 n\rfloor$. The inequality $m/n\le m/2^m$ and the convergence $m/2^m\to 0$ prove that this overhead is sublinear. For any nonnegative integer sequence $r(n)=o(n)$ the same sublinear error $e(n)=r(n)+12+4\lfloor\log_2 n\rfloor$ works for all codes satisfying $2d\le n+r(n)$ in both models.

## 6. Formal scope

| Lean declaration | Content |
| --- | --- |
| [Width.slab](WidthCharge.lean) | Injective extension with endpoint records |
| [Width.pool_cut](WidthCharge.lean) | One vertical cut contains every label of the local set |
| [Width.row_eq and Width.word_in_pool](WidthRows.lean) | Stable comparisons and containment of every stopping word |
| [Width.count_one](WidthRows.lean) | Summation over protected gaps |
| [Width.build](WidthGrid.lean) | Simultaneous compression preserving both models |
| [Width.overlap_budget](WidthDepth.lean) | Theorem 1, stated in terms of the input code |
| [Width.excess and Width.half_depth](WidthDepth.lean) | Explicit exponent and a uniform sublinear error |

The metric formalized in Lean counts inequalities. The corresponding vertex bound follows from the polygon argument in the previous paper. These results concern existence over the reals. They give no estimate for coordinate bit lengths. See the [verification instructions](README.md) and [kernel replay](ProjectReplay.log). This manuscript and the formal proofs were developed with AI assistance. No claim of priority or external peer review is made.
