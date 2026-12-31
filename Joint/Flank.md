# Two-sided obstructions and weighted bounds for planar convex codes

[Main results](FlankBound.lean) · [Polygonal models](FlankBudget.lean) · [Four-way count](FlankRoutes.lean) · [Geometry](FlankLift.lean)

## 1. Statements

Let $\mathcal C\subseteq 2^{[n]}$ contain the empty word. A realization of $\mathcal C$ assigns a planar convex set to each label so that the exact sets of labels present at the points of the plane are the words of $\mathcal C$. We consider open sets and closed sets separately. We allow empty sets and allow lower-dimensional sets in the closed model. Cost is the total number of real affine inequalities in a bounded polygonal realization. The inequalities are strict in the open model and weak in the closed model. Each result assumes realizability and provides an upper bound in the same model.

We say that $\mathcal C$ is **locally intersection closed** if $A\cap B\in\mathcal C$ whenever $A,B,M\in\mathcal C$ and $A\cup B\subseteq M$. Equivalently, the words contained in each maximal word form an intersection-closed family.

For $i\in M\in\mathcal C$ let
$$
s_M(i)=\{W\in\mathcal C: W\subseteq M,\ i\in W\}.
$$
Let $d\le n$ bound the number of distinct columns $s_M(i)$ as $i$ ranges over $M$, for every word $M$. We can always take $d$ to be the maximum number of labels present at a point. Counting distinct columns can improve on this choice, as illustrated in [the preceding paper](Columns.md#2-an-example-with-almost-complete-overlap).

Put
$$
\varphi=\frac{1+\sqrt 5}{2},\qquad t(d)=d-\lfloor\log_3(2^d)\rfloor.
$$

**Theorem 1.** If $\mathcal C$ is locally intersection closed, its cost is at most
$$
282000\,n^{10}\,2^d\left\lceil\varphi^{t(d)}\right\rceil .
$$
In particular, taking $d=n$ gives an exponential base of at most $2\varphi^{1-\log_3 2}=2.38869728\ldots$, up to a polynomial factor. If $250d\le199n$, then the cost is at most $2^{n+o(n)}$. The same holds with sublinear additive slack, as quantified below.

The [previous result](Columns.md) had $2^{t(d)}$ in place of the ceiling in Theorem 1. The improvement comes from a geometric statement about the two directions of escape and a counting argument with four recoverable messages.

**Theorem 2.** Choose a set of labels $E$ such that
$$
A,B,M\in\mathcal C,\quad A\cup B\subseteq M,\quad
A\cap E\subseteq B\cap E
\quad\Longrightarrow\quad A\cap B\in\mathcal C.
$$
Let $z$ bound the number of distinct columns contributed by $M\cap E$ in each matrix. The cost is at most
$$
282000\,n^{10}\,2^d
\left\lceil (5/3)^{t(d)}(9/5)^z\right\rceil .
$$

The second statement does not assume local intersection closure. The condition is automatic for $E=[n]$, but its bound can then be weaker than the unconditional [base-three estimate](Restore.md). Theorem 1 uses a different choice of weights when $E$ is empty.

**Uniform consequences.** Let $r(n)$ be any nonnegative integer-valued function with $r(n)=o(n)$. In Theorem 1 suppose $29388d\le23393(n+r(n))$. In Theorem 2 suppose $189535d+126352z\le149000(n+r(n))$. Each hypothesis implies an upper bound of the form $2^{n+b(n)}$, with a single $b(n)=o(n)$ chosen before the codes. See [Flank.local_limit and Flank.limit](FlankBound.lean). The condition $250d\le199n$ corresponds to 79.6 percent and implies the first inequality with $r=0$.

## 2. The geometric input

Here we recall the reduction used by the Lean proofs. Full details of the shared steps appear in [the construction with licensed cuts](Outlet.md), [the selected-comparisons argument](Trace.md), and [the local column argument](Columns.md).

Clip the given realization about its finitely many chosen word witnesses. Describe each nonempty region on its projection interval by a convex lower graph $F_i$ and a convex negative upper graph $G_i$, so the vertical tests are $F_i(x)\triangleleft y$ and $G_i(x)\triangleleft-y$. The symbol $\triangleleft$ stands for $<$ or $\le$ as appropriate. Use the interior of the projection in the open case. A preliminary directed subdivision gives piecewise affine data with the same code. Projection endpoints and witnesses are retained. In this reduction a projection can be empty or a singleton, and the endpoint slices are treated separately.

With $q$ recording the model, define the row of an active label by
$$
R_i(x)=\{j\ \text{active}: F_i(x)+G_j(x)\triangleleft0\}.
$$
A protected set $D$ of at most $k=2n+3n^2$ sites contains all projection endpoints. It preserves both cross tests for convex majorants fixed on $D$, by pinning the extreme nonpositive sites and a strictly negative site when one exists for each pair. The active labels and rows are constant inside a gap of $D$.

A lower cut $A$ selects only levels strictly below all unselected levels, comparing active labels. A cut is licensed if splitting $i\in A$ from $j\notin A$ with the same row entails $A\cap R_i\in\mathcal C$. It is row ordered if every omitted row is contained in every selected row. The upper definition interchanges $F,G$.

Use marks $T$ consisting of witnesses and projection endpoints, and enlarge them by neighboring samples to a set $R$ of at most $m$ sites. We need $m\ge3(|\mathcal C|+2n)$. The [name bound](ColumnWords.lean) gives $|\mathcal C|\le1+2kn2^d$, so $m=39n^3 2^d$ suffices for $n\ge1$.

Take pointwise maximal continuous convex majorants $u_i$ of $F_i$ with the following constraints, and proceed independently for the negative upper side.

* They are fixed on $D$ and respect original weak comparisons at $T$.
* Away from $D$, every cut is licensed. In the short corridors adjacent to $T$ the cut must also be an original cut.
* The original weak comparisons between selected labels in $E$ hold everywhere.

Off $D\cup R$ the rule in the second item is locally constant. The comparisons in the third item can vary even inside one such interval. This distinction matters in the proof below. Maximality follows by taking suprema of increasing chains. The majorants are affine on a common finite mesh $s$ refining the relevant sites, by replacing their values on compatible gaps by chords. We use [Flank.paired](FlankModel.lean) for the simultaneous construction.

## 3. Why both directions must occur

Fix one side. At a regular slope $p$ the tilted values $u_i(x)-px$ at distinct mesh abscissas are unequal, even across labels. Only finitely many slopes are excluded. Suppose $i$ attains its minimum at $x$. At the height $t=u_i(x)$ let the packet consist of the graphs tied there. A tied label is an obstruction if it drops strictly below $L(y)=t+p(y-x)$ somewhere on the mesh. By convexity such a drop is on only one side of $x$. Every other tied graph is strictly above $L$ away from $x$ on its domain, by regularity and interpolation.

**Lemma 3.** Outside $D$ there is an obstruction. Outside $D\cup R$ either some obstruction is in $E$ or there is an obstruction on each side.

*Proof.* The first part is the usual common lift of all tied graphs if none obstructs. For the second part, suppose that no obstruction belongs to $E$ and all obstructions drop on the same side. Write $B$ for the tied nonobstructing labels. Replace $u_i$ for every $i\in B$ by its maximum with $L+\varepsilon$. For sufficiently small $\varepsilon>0$ all changes lie in an arbitrarily small neighborhood of $x$. There the lifted line stays below all levels strictly higher at $x$. Strict comparisons between the original majorants at $x$ persist locally. All changes avoid $D\cup R$.

Consider any new cut $A$ at $y$. Some omitted lifted label overtook a selected label. Consequently every selected active level is below $L(y)+\varepsilon$. No active member of $B$ is selected. The selected level in the violated comparison belongs to the packet and is stationary. All active labels strictly below the packet at $x$ are therefore selected, and those strictly above it are omitted.

Enlarge $A$ downwards in the old order at $y$, obtaining a cut $W$ by also including every active level no greater than a selected active level. Every addition belongs to $B$. Put $H=A\cup(\mathrm{packet}\setminus B)$. At a nearby point on the common side of the drops, all obstructions are strictly below $L$ and all members of $B$ are strictly above it. The finiteness of the packet allows a single point for all drops. Thus $H$ occurs there as an old cut. We have
$$
W\cap H=A,\qquad H\cap E=A\cap E .
$$
Inactive labels leave these identities unchanged. This is [Flank.recut](FlankCuts.lean).

The old cut $W$ is permitted at $y$. The license and the corridor condition for $H$ transfer to $y$ because the rule is locally constant. Row order transfers as well. The lift respects selected comparisons at $y$. In fact an order violation involving two selected labels would require a stationary obstruction in $E$ ([protected_test](TraceShift.lean)). Consequently $H$ satisfies the selected comparisons at $y$ by the displayed trace identity. This step avoids transporting the selected comparisons from one point to another.

By [the comparable-trace intersection lemma](TraceMeet.lean) applied at $y$, $W\cap H$ is licensed. In a corridor both cuts are original cuts at $y$ and so is their intersection. Thus the lifted family is feasible, contrary to maximality since the exposed label was raised. $\square$

The proof in [Flank.approved, stalled and fork](FlankLift.lean) works for either model.

On an open gap of $D$, restrict to a class of active labels having equal rows. All tied obstructions stay in that class. A common word $M$ contains the class and the relevant passing sets. Equal columns in $M$ force the majorant graphs to coincide throughout the closed gap. Choose one representative of each column in the class, retaining the label currently being counted. Mark a representative as selected if its column is contributed by $M\cap E$. There are at most $d$ representatives and at most $z$ selected ones.

Restrict $s$ to the closed gap. A strict drop beyond an endpoint is still a strict drop at that endpoint by convexity. A slope regular on the smaller family can first be perturbed on the full mesh, preserving strict comparisons. Regularity on the restricted mesh then recovers strict drops at the original slope. Each drop is on the same side after restriction, by convexity. This proves the two alternatives of Lemma 3 with the two gap endpoints in place of $D$, as formalized in [Flank.localized](FlankTransfer.lean).

## 4. Four messages from one node

Work in the restricted family on the closed gap. Write $I$ for its labels, $E'$ for its selected labels, and $D'$ for the two endpoints. A **node** is a pair $(A,x)$ with $A\subseteq I$ and a sample $x$ for which some regular slope $p$ gives the minimum
$$
\min_{i\in A,\ y\in s}\{u_i(y)-py\}
$$
at $x$ with a unique label $i$. Here and below $s$ denotes the restricted mesh. All retained graphs are defined throughout the gap. We call $i$ the origin label. For each node choose one witness $p$. A singleton node is a corner of a graph.

At any position and height call a tied label **eligible** if some regular slope exposes that label on its own at the position with no selected obstruction. Eligibility depends on the position, height, and family. It does not depend on the source support or its chosen slope.

**Lemma 4.** At a node outside $D'\cup R$ with no selected obstruction at the chosen slope, one can choose a left and a right obstruction that are both ineligible.

*Proof.* Consider left drops. They persist when the slope decreases. If every left obstruction at $p$ were eligible, choose a witnessing slope for each. Take the maximum of these slopes and $p$. It still witnesses some tied origin with no selected obstruction. Lemma 3 gives a left drop at that slope. The dropping label also drops at $p$, so its own witnessing slope was among those considered. The drop persists there, a contradiction. For right drops use the minimum. $\square$

This argument is [Flank.extremes](FlankRead.lean).

A message consists of a destination node $(B,y)$ and a bit telling whether $y$ is to the left or right of $x$. For an obstruction $j$ let $y_j$ minimize its tilted value at $p$. This minimum is strictly below the source value and occurs on the side of the obstruction. If $j$ is selected, send a single message to $(A\cup\{j\},y_j)$. Otherwise, in the absence of any selected obstruction, take the two labels of Lemma 4. Call them $j,k$ in order of increasing tilted minimum. The minima differ because their positions lie on opposite sides and $p$ is regular.

Use the following four destinations.

1. Send to $(A\cup\{j\},y_j)$.
2. Send to $(A\cup\{k\},y_k)$.
3. Send to $(A\cup\{j,k\},y_j)$. The comparison of the two minima ensures that $j$ wins the enlarged support.
4. If $i$ is the only eligible label at its height, send to $((A\setminus\{i\})\cup\{j,k\},y_j)$. Otherwise choose a second eligible label $l$. If $l$ obstructs at $p$, send to $(A\cup\{l\},y_l)$. If it does not, use $l$ as a helper. Fix any linear ordering of labels. Choose $h$ from $j,k$ so that $y_h$ is to the right for $i<l$ and to the left for $l<i$. Send to $(A\cup\{h,l\},y_h)$.

All four supports differ. Indeed every other label in the packet is outside $A$ by uniqueness at the source. In step 4 either $i$ disappears or the fresh label $l$ appears. All destinations have at least two labels. The helper never lowers the source minimum, and an opposite obstruction carried in steps 3 and 4 has a strictly higher minimum than the destination label. Hence the chosen slope certifies a unique origin at each destination. See [Flank.Landing.arrive](FlankLand.lean) and [the four constructions](FlankMail.lean).

**Lemma 5.** A message determines its source node.

*Proof.* The destination has a unique lowest label $h$ at $y$. At $x$, it is tied with at least one other destination label. This is still true after deletion of $i$ in step 4 because the opposite obstruction remains. Strictly between $x$ and $y$, the tilted graph of $h$ lies below the source value by convexity. Every other destination label is at or above the source value there. This holds for old support labels and a nonobstructing helper by their definitions. For a carried opposite obstruction it follows from the impossibility of strict drops in both directions. Thus $x$ is the nearest sample to $y$ on the indicated side where $h$ ties another destination label.

If $h$ is selected, the support is $B\setminus\{h\}$. Otherwise use the packet at the recovered point and height. If $i$ was deleted it is the unique eligible label in the whole packet. In the other cases, among eligible labels in the packet belonging to $B\setminus\{h\}$ we see either $i$ alone or the pair $i,l$. In the latter case take the smaller for a rightward move and the larger for a leftward move. These rules are consistent in the unique-eligible case. The original support consists of the recovered $i$ and all destination labels outside the packet. $\square$

The Lean proof records uniqueness in [Flank.Passage.unique and Flank.content.unique](FlankRead.lean) and [Flank.mails.unique](FlankMail.lean). Only the source node is needed for disjointness. Recovering its chosen slope is unnecessary.

## 5. Multiplicative weights

Give each unselected label weight $\alpha$ and each selected one weight $2$. A support has weight $\mu(A)$ equal to the product over its labels. We choose a reserve $\beta$ with
$$
\tfrac12\le\alpha\le1,\qquad
\beta\le\alpha^2,\qquad
\beta\,w_i\le\alpha^2\ \text{for every label weight }w_i,\qquad
2\alpha+\alpha^2+\beta\ge2 .
$$

For a selected obstruction the destination has weight exactly $2\mu(A)$. In the four-message case the first three weights are at least $\alpha\mu(A),\alpha\mu(A),\alpha^2\mu(A)$. The last is at least $\beta\mu(A)$ even if $i$ is removed, since adding two labels multiplies by at least $\alpha^2$ and removing $i$ divides by $w_i$. Thus the outgoing total at any node off $D'\cup R$ is at least twice its weight. The two choices used here are

| Case | $\alpha$ | $\beta$ | $c=1+\alpha$ | $\delta$ |
| --- | --- | --- | --- | --- |
| $E'=\varnothing$ | $\varphi-1$ | $(\varphi-1)^2$ | $\varphi$ | $2$ |
| General | $2/3$ | $2/9$ | $5/3$ | $9/5$ |

In both rows $3\le c\delta$. In the first row the factor $\delta$ will occur to the zeroth power.

By Lemma 5 the message sets from distinct sources are disjoint. Each nonsingleton destination can receive at most two messages, one per side. No singleton receives any. Summing and canceling leaves the total singleton weight bounded by the weight of the nodes over $D'\cup R$. Every singleton has weight at least $1/2$. In particular the number of distinct corner positions is bounded by twice the total weight above those exceptional sites, even if we allow arbitrary exposed supports there without the uniqueness condition. See [Flank.routes and Flank.cancel](FlankRoutes.lean).

## 6. Estimating the mass on the exceptional sites

Put $d'=|I|\le d$. Let $C_x$ count the exposed supports at $x$ with each included label given either of two colors. The [colored volume estimate](OutletVolume.lean), using only the single obstruction off $D'$, gives
$$
\sum_x C_x\le(d'+1)3^{d'}|D'|.
$$

At fixed $x$, group the exposed supports by a minimizing label $i$ and the number of labels lying everywhere above or on the supporting line to the left of $x$, including $x$. At most $d'(d'+1)$ groups suffice. Within a group the left-hand tests have identical passing sets, by monotonicity in the slope. The union of two supports is exposed at the smaller of their witnessing slopes, using the left-hand tests and the easier right-hand tests there. A largest support $V$ in a nonempty group therefore contains every member. A support of size $b=|V|$ gives $3^b\le3C_x$ by retaining $i$ and allowing either color or absence for all other labels of $V$.

The total weight in the group is at most
$$
\sum_{A\subseteq V}\mu(A)=\prod_{i\in V}(1+w_i)
\le c^b\delta^{|E'|}.
$$
For any nonnegative integers $t,M$ with $c^t\delta^{|E'|}\le M$, multiplying the group estimate by $3^t$ gives an upper bound of $3^t M+3M C_x$. For $b\le t$ use the first term, and for $b>t$ use $c^{b-t}\le3^{b-t}$ and the second term. This is [Flank.group_sum](FlankVolume.lean).

Assume $3^d\le3^t m$, which forces $m\ge1$. There are at most $m+2\le3m$ exceptional sites. After summing over them, using the volume estimate and canceling $3^t$, the number of corner positions is at most
$$
V_0=2d(d+1)\,[3+6(d+1)]\,m M .
$$
The two rows of the table allow the respective choices
$$
M=\left\lceil\varphi^t\right\rceil,\qquad
M=\left\lceil(5/3)^t(9/5)^z\right\rceil.
$$
See [Flank.count and Flank.local_count](FlankCount.lean). The count applies anew on each gap for the representative system containing the particular label whose corners are being bounded.

## 7. Returning to the planar code
The count on the representative system is used separately for each original label, so no label is lost in reconstruction. There are at most $k$ gaps and $k$ protected sites. Thus at most $U=nk(1+V_0)$ corner positions are needed on either side. Add the marks and immediate neighbors as in [the previous geometric construction](Columns.md#7-recovering-the-two-models). Its profile perturbation restores the strict orders at the witnesses. The selected comparisons ensure that intersections arising from the maximum with the original functions are licensed. The cross tests remain protected, so no new word occurs. This produces a mesh of size at most $3(m+2U)$, with two polygonal descriptions per label. Their combined cost is at most
$$
n[8+12(m+2U)] .
$$
These steps are implemented in [Flank.pair_cost and Flank.thin](FlankModel.lean) and [Flank.open_model, closed_model and result](FlankBudget.lean).

For $n>0$ take $m=39n^3 2^d$ and $t=t(d)$. Then $3^d\le3^t m$, $k\le5n^2$ and $V_0\le2340 n^6 2^d M$. Substitution gives the two claimed bounds. The zero-label case has zero cost. The more general [Flank.trade](FlankBudget.lean) allows $2^a$ in place of $2^d$ in the cost if $|\mathcal C|\le2^a$ and $3^d\le3^t 2^a$, with the same two options for $M$ at that $t$.

Here is the arithmetic behind the uniform statements. We use
$$
3^{94}\le2^{149},\qquad
\varphi^{157}\le2^{109},\qquad
(5/3)^{1000}\le2^{737},\qquad
(9/5)^{1000}\le2^{848}.
$$
The first implies $149t(d)\le55d+148$. In Theorem 1 the exponent of two needed for $2^d M$ is at most $d+\lceil109t(d)/157\rceil$. In Theorem 2 it is at most $d+\lceil(737t(d)+848z)/1000\rceil$. Under the corresponding hypotheses in Section 1 each is at most $n+r(n)+2$. A single $O(\log(n+2))$ exponent allowance absorbs $4\cdot282000 n^{10}$. The [Lean proofs](FlankBound.lean) use exact inequalities, including the rational bound $\varphi\le1.618034$.

## 8. Scope and verification

The proofs concern the total number of affine inequalities with real coefficients. They are existence results and do not bound the bit size of the coefficients. The decimal base in Section 1 is an interpretation of the exact integer bound by elementary logarithm identities. Neither theorem establishes $2^{n+o(n)}$ for all planar convex codes. Even in the locally intersection-closed case the estimate still loses a factor when $d$ approaches $n$ and the number of words is large.

The proof chain runs from the geometric maximality argument through the weighted count to both models. The [verification guide](README.md) describes the dependencies and replay procedure. Each module has a compiler log and an independent replay record. See also the [joint kernel replay log](ProjectReplay.log). These notes and the formalization were prepared with AI assistance. No claim of priority or peer review is made.
