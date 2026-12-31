# Branching at exposed corners of planar convex codes

[Formal bound](OutletBound.lean) · [Realization theorem](OutletBudget.lean) · [Geometric reduction](OutletModel.lean) · [Counting](OutletVolume.lean)

## 1. Statement

Let $\mathcal C\subseteq 2^{[n]}$ be a code with $\varnothing\in\mathcal C$. A realization assigns one set in the plane to each label. The sets of labels present at the individual points of the plane must be exactly the words of $\mathcal C$. We use two models, open convex regions and closed convex regions. Empty regions are permitted, as are lower-dimensional regions in the closed model. The cost of a polygonal realization is the total number of affine inequalities used to describe its regions, strict in the open model and weak in the closed model. We seek bounded output.

Here is the extra hypothesis used in this paper.

> **Local intersection closure.** If $A,B,E\in\mathcal C$ and $A\cup B\subseteq E$, then $A\cap B\in\mathcal C$.

Equivalently, the words contained in each maximal word are closed under binary intersection. Full intersection closure suffices. For example, the family consisting of the empty word and the words $\{1,2\},\{2,3\}$ satisfies the local condition without being intersection closed. This example only distinguishes the combinatorial conditions.

**Theorem 1.** Suppose $\mathcal C$ satisfies local intersection closure, has $w$ words and admits a planar realization in one of the two models. Let $m,t$ be nonnegative integers such that

$$
3(w+2n)\le m,\qquad 3^n\le 3^t m.
$$

Put

$$
\begin{aligned}
k &= 2n+3n^2,\\
U &= n(n+1)\big[1+3(n+1)k\big]\,2^t m+2^n k,\\
B &= n\big[8+12(m+2U)\big].
\end{aligned}
$$

There is a realization of cost at most $B$ in the same model. Both bounds are proved in [Outlet.bound](OutletBudget.lean). The two implications in the theorem concern the two models separately.

**Corollary 2.** The cost is at most

$$
13628\,n^6\,2^{n+(n-\lfloor\log_3(2^n)\rfloor)}.
$$

In particular an admissible exponential base, up to a polynomial factor, is $2^{2-\log_3 2}=2.58304046866\ldots$. If a sequence of such codes has $w=2^{o(n)}$, the upper bound improves to $2^{n+o(n)}$, with no condition on the maximum word size.

The [earlier estimate](Restore.md) applies to arbitrary codes. It already gives the latter conclusion for sufficiently small maximum word size. The present proof gives a different sufficient condition and a sharper worst-case upper bound under local intersection closure. It does not establish base two for the entire class or for unrestricted codes.

## 2. From planar geometry to legal cuts

We give the reduction for both models together. Clip the input by a common ball containing a representative point of every word in its interior, using the open or closed ball as appropriate. Outside that ball only the empty word can be added. The regions now have compact closures. Write each nonempty region on a projection interval $[l_i,r_i]$ by a convex lower function $F_i$ and a convex negative upper function $G_i$. Both are continuous on the closed interval. In the open model the domain test is $l_i<x<r_i$ and the height tests are $F_i(x)<y$ and $G_i(x)<-y$. The closed model uses weak tests throughout. An empty projection can be encoded with $r_i<l_i$.

Let $T$ consist of all projection endpoints and the abscissas of the chosen representatives. Then $|T|\le w+2n$. Use [the directed subdivision](ClosedAxis.lean) to replace the boundaries by linear interpolation on a finite mesh $L$ containing $T$. The exact slices at $T$ are unchanged. On each open gap all active comparisons reduce to those at a suitable endpoint, where the relevant labels are active. This is the earlier [open](ExpTransfer.lean) and [closed](ClosedTotal.lean) slice transfer argument. In particular no new word appears. The [initialization lemma](OutletStart.lean) also ensures that weak orders on the interior of a gap hold at both endpoints for every pair present in the interior. We use $F,G$ for these interpolated families. The size of $L$ will disappear from the count.

Write $\triangleleft$ for $<$ or $\le$ according to the model. Away from projection endpoints, work with the labels whose closed domains contain $x$. For such a label $i$ put

$$
R_i(x)=\{j:x\in[l_j,r_j],\ F_i(x)+G_j(x)\triangleleft 0\}.
$$

Both signs of every cross comparison can be protected simultaneously. On the common domain of $i,j$ take the two extreme points of the compact nonpositive sublevel set of $F_i+G_j$, if nonempty. Add one strictly negative point if one exists. Any convex majorants of the two functions fixed at these points preserve both tests everywhere. Nonpositivity follows by interpolation. Every interior point lies between the strict sample and a weak endpoint, or is the strict sample itself. When no strict sample exists, a majorant cannot create one. Include projection endpoints in the resulting set $D$. We have $|D|\le k$, and all rows are constant on each open component of $\mathbb R\setminus D$ for active labels. See [OutletPins](OutletPins.lean).

A lower cut $A$ at $x$ places every selected active label strictly below every unselected active label in the order of the lower functions. Inactive labels play no role. A cut is **licensed** if, whenever it separates active $i\in A$ and $j\notin A$ with $R_i=R_j$, the word $A\cap R_i$ belongs to $\mathcal C$. Use the symmetric definition on the negative upper side.

Every original cut is licensed. Indeed a threshold separating the two parts of the cut exists by finiteness. For any threshold splitting a common row, the opposite passing set is exactly that row. Membership in the opposite passing set implies membership in $R_i$ by the selected lower test. Membership in $R_j$ implies passing the opposite test by the failed lower test. The same argument applies to new majorants with both cross signs preserved. If neither side splits a common row then both cuts are old cuts. Reversing an old comparison would force equality of the two rows by the old and new cross comparisons. In this remaining case the two cuts can be read simultaneously at an old height. The finite threshold argument, including the distinction between open and closed endpoints, is [Outlet.combine](OutletCuts.lean).

We will also use the following fact exactly once in the geometric construction.

**Lemma 3 (intersecting cuts).** Call a cut row ordered if $R_j\subseteq R_i$ whenever $i$ is selected and $j$ is omitted, with both labels active. Every cut of either the original lower functions or the new ones with invariant cross signs has this property. Under local intersection closure the intersection of two licensed row-ordered lower cuts is licensed.

*Proof.* Suppose $A\cap B$ selects $i$ and omits $j$ in the same row $R$. By symmetry take $j\notin A$. We know that $A\cap R$ is a word. If $B$ contains it, we are done. Otherwise choose $k\in A\cap R$ outside $B$. Row order gives $R=R_j\subseteq R_k\subseteq R_i=R$. Thus $B\cap R$ is also a word. Both words are contained in

$$
P_R=\{h\in R:R\subseteq R_h\}.
$$

All labels of $P_R$ occur together in some original word. Indeed every lower endpoint indexed by $P_R$ passes the cross test against every negative upper endpoint indexed by $P_R$. A common height follows by taking finite extrema, with the empty case immediate. Local intersection closure now gives $(A\cap B)\cap R$. The symmetric argument applies to the other side. $\square$

The formal proof is [Outlet.license_inter](OutletMeet.lean). The common-word qualification is essential to the stated hypothesis.

## 3. A maximal family with finitely many changes of rules

Enlarge $T$ by its immediate neighbors on $L$, obtaining $R$ with $|R|\le 3|T|\le m$. Call an open gap of $R$ incident to $T$ a corridor. Such a gap is also a gap of $L$.

On the lower side consider continuous convex majorants $u_i\ge F_i$ on the original intervals subject to the following conditions.

1. Values on $D$ are fixed.
2. At $T$ every old weak order is respected, including equalities.
3. Outside $D$ all cuts are licensed. In a corridor every cut must also be an original cut at that abscissa.

The last rule is a predicate on $x$ and the selected labels. It is locally constant outside $D\cup R$ because all rows there are constant locally and original orders are constant inside corridors. No independence of the values of the different functions is assumed. The original family is feasible.

Choose a pointwise maximal family. To justify existence, an increasing chain has a pointwise supremum bounded by the chords between fixed domain endpoints. The supremum is convex and continuous, using the endpoint bounds and the original minorant at the endpoints. It respects the fixed values and weak orders. A strict cut of the supremum is already a cut of one chain member, since the finitely many strict comparisons can be attained simultaneously. The maximal principle therefore applies. Do this independently on the upper side to obtain $v$. The protected comparisons couple the two families.

Use a common fine directed mesh $s$ refining $L\cup D\cup R$. Its open gaps have a distinguished endpoint with the same active labels and the same cut rules as the interior, whose weak orders hold at both endpoints. This follows by subdividing the new strips with the indicated positions protected. On such a gap we may replace all active graphs on one side by their chords. Convexity is preserved, the endpoints are fixed and each new cut is a cut at the distinguished endpoint. Maximality forces the graphs already to be straight on the mesh. See [OutletMax](OutletMax.lean), [OutletRooms](OutletRooms.lean), [OutletGuide](OutletGuide.lean) and [OutletPair](OutletPair.lean).

## 4. Two obstructions at unmarked sites

We describe the argument for $u$. Choose a regular slope $p$, meaning that the tilted heights $u_i(x)-px$ at distinct sample abscissas are never equal, even across different labels. Only finitely many slopes are excluded. A pair $(A,x)$ is exposed if the minimum of these tilted heights over labels in $A$ and their samples occurs at $x$ for some regular $p$. A singleton exposure is called a corner. This convention can include endpoints.

Suppose $x\notin D$ and $i\in A$ gives such a minimum. At $(x,u_i(x))$ consider all tied graphs. A tied graph is an obstruction if it goes strictly below the supporting line of slope $p$ at some sample. Every other tied graph lies strictly above that line at all other abscissas of its domain, by regularity and interpolation.

**Lemma 4.** There is at least one obstruction. If also $x\notin R$, there are at least two distinct obstructions.

*Proof.* Raise every tied nonobstructing graph by taking its maximum with a common parallel line just above the supporting line. This changes the functions only in an arbitrarily small neighborhood of $x$. There the lifted line stays below all graphs above the tied group at $x$, and all strict inequalities at $x$ persist for the old graphs. The exposed graph increases at $x$.

If every tied graph can be lifted, there is no new cut. The common maximum preserves weak comparisons at a mark. This contradicts maximality. Now suppose there is just one obstruction $j$ and $x\notin R$. We can stay away from marks and keep the rule for allowed cuts constant. Any new cut must select $j$ and omit all lifted graphs in the tied group. Indeed a new separation requires a previously higher selected graph to be overtaken by a raised unselected graph. All selected and omitted labels outside the group must be on their respective sides of its height. Along the segment from $x$ towards a sample where $j$ dips below the line, $j$ is strictly below all the lifted candidates even before the lift. The proposed cut thus already occurs arbitrarily near $x$. It is allowed, again contradicting maximality. $\square$

This is [Outlet.fork](OutletShift.lean), with the local estimates in [OutletLocal](OutletLocal.lean). The proof of this lemma needs no intersection hypothesis.

## 5. Counting supports with and without colors

Let $N$ consist of the exposed pairs $(A,x)$ and let $N_R$ consist of those over $R$. For each obstruction $j$ at an exposure, choose the unique abscissa $y$ minimizing the tilted height on $j$. The obstruction lies outside $A$. Draw a directed edge

$$
(A,x)\longrightarrow (A\cup\{j\},y).
$$

At the target, $j$ is the unique lowest active label of the enlarged support at $y$. Hence the target determines the added label and the preceding support. There are at most two incoming edges, one for each side of $y$. To see uniqueness on a side, suppose a second predecessor has abscissa strictly between $x$ and $y$. Its contact with $j$ and the old support forces its tilted height on $j$, at the first slope, to be at least the height at $x$. Convexity and the strict drop from $x$ to $y$ force the opposite inequality. This argument is also the link uniqueness lemma in [ExpCharge](ExpCharge.lean).

Let $C_1$ be the number of distinct singleton corner positions. No edge enters a singleton. Outside $D\cup R$ we have two outgoing edges, and outside $D$ at least one. Comparing incoming and outgoing edges, with a harmless relaxation of the factor on $N_R$, gives

$$
C_1\le 2^n|D|+|N_R|.
$$

See [Outlet.cancel](OutletRoute.lean). To bound $N_R$, allow each label of a support to have one of two colors. There are three states per label including absence. Every colored node away from $D$ can be routed injectively to a node with one more label, storing the side in the new label's color. Following routes ends over $D$ after at most $n$ steps. Since all incoming routes are unique, the total number of colored nodes is at most $(n+1)3^n|D|$.

For a fixed abscissa $x$ and possible minimizing label $i$, group the slopes by the number of labels whose samples to the left of or at $x$ all lie on or above the line through $(x,u_i(x))$ of slope $p$. The set of these labels increases with $p$, so equal counts imply identical sets. The analogous right-hand condition weakens as $p$ decreases. Two supports exposed in the same group therefore have their union exposed at the smaller slope. A largest support of cardinality $b$ contains the whole group.

There are at most $2^b$ uncolored supports in the group. Conversely the largest support gives at least $3^{b-1}$ colored nodes over $x$, by keeping $i$ and allowing either color or absence for each other label. Write $c_x$ for the total number of colored nodes there. For any integer $t\ge0$,

$$
2^b\le 2^t+3(2/3)^t c_x.
$$

Use the first term if $b\le t$ and the second otherwise. At most $n(n+1)$ groups suffice at each $x$. Summing over $R$ gives

$$
|N_R|\le n(n+1)\left[2^t|R|+3(2/3)^t(n+1)3^n |D|\right].
$$

The hypotheses on $m,t$ imply $C_1\le U$ on each side. The full count, including the finite grouping and the colored estimate, is in [OutletVolume](OutletVolume.lean). In particular the proof never counts a mark just once regardless of how many supports are exposed there.

## 6. Recovering witnesses while keeping the same code

We have controlled the number of corners, but weak orders at $T$ may have collapsed strict comparisons. We repair this separately on each side. On $R$ take negative data $K_i$ on a common convex background with a strict bend at every mark. At the marks add a sufficiently small positive multiple of $\exp(F_i(x))$ to the background. The data remain convex and negative. Strict bends absorb the middle perturbations at marks, and positive changes at the endpoints of a triple only help elsewhere. Linearly interpolate on $R$, using a convex extension outside its span. This construction is made in [OutletProfile](OutletProfile.lean).

For $\epsilon>0$ set

$$
H_i=u_i+\epsilon K_i,\qquad W_i=\max(F_i,H_i).
$$

Use the symmetric construction on the negative upper side. The resulting functions are convex and continuous. They lie between the original and maximal functions and are fixed on $D$, so both cross signs remain unchanged. At $T$, the order of the profile agrees with the original strict order. Adding it restores strictness, and taking the maximum with $F_i$ preserves it. Thus every old slice at a mark is retained up to a change of threshold.

We verify that no extraneous word appears. At $D$ the values are unchanged. At a mark the lower cuts are original cuts. In a corridor the rule for $u$ preserves the old weak order. The same is true of the profile there by linear interpolation and the endpoint comparisons in Section 2. Hence every lower cut remains an original cut. At every other position all active profiles on that side have the same value. A passing set for $W$ is then the intersection of an original passing set with a passing set for $u$, both licensed and row ordered. Lemma 3 applies. Repeat for the opposite side and use the simultaneous threshold argument in Section 2. This is the step where the local intersection hypothesis enters. See [OutletBlend](OutletBlend.lean) and [OutletOutput](OutletOutput.lean).

## 7. Pricing the maximum of the two functions

Choose $\epsilon$ small enough that $H_i(x)\ge F_i(x)$ whenever $x$ is a sample of the fine mesh and $u_i(x)>F_i(x)$. This is possible simultaneously for all labels and samples by finiteness. Form $r$ from $R$ and the distinct singleton corner positions on both sides. Then $|r|\le m+2U$. The maximal graphs are affine on gaps of $r$, by [corner compression](ExpCorners.lean) and linearity on the fine mesh. The profiles are also affine there.

Add the immediate neighbors of $r$ in the fine mesh $s$ and call the result $M$. We have $|M|\le3|r|$. On each gap $[a,b]$ of $M$ in a label's domain we claim that

$$
W_i=\max\{\operatorname{chord}_{a,b}F_i,\operatorname{chord}_{a,b} H_i\}.
$$

The second chord equals $H_i$. If $a,b$ are consecutive in $s$, the claim follows by linearity. Otherwise both endpoints are strictly inside one gap of $r$ because of the immediate neighbors. If $F_i<u_i$ at both endpoints then $F_i\le H_i$ there, so the first chord lies below the second. If $F_i=u_i$ at one endpoint, the convex function $F_i$ touches the affine majorant $u_i$ at an interior point of the larger gap. Convexity gives equality throughout that gap. This proves the claim. In particular a crossing of the two chords inside a gap does not require a new grid position. See [OutletContact](OutletContact.lean).

Thus each region is the intersection of two polygonal descriptions on $M$. Include the projection constraints and the possible vertical singleton tests. Each of the two descriptions uses at most $4+2|M|$ inequalities per label for either model, by [OutletSides](OutletSides.lean) and [OutletBudget](OutletBudget.lean). Summing gives $B$. Containment in the clipped realization gives bounded output.
For the exponent estimate choose $m=9\cdot 2^n$, which suffices since $w\le2^n$ and $n\le2^n$, and $t=n-\lfloor\log_3(2^n)\rfloor$. More generally if $w,n\le2^a$, $n\le a+t$ and $3^n\le3^t 2^a$, take $m=9\cdot2^a$. For $n\ge1$ use $k\le5n^2$ and $n(n+1)[1+3(n+1)k]\le62n^5$ to get $U\le563n^5 2^{a+t}$ and $B\le13628n^6 2^{a+t}$. The case $n=0$ has zero cost. For $w\le2^{d(n)}$ with $d(n)=o(n)$ take $t=n$ and $a=d(n)+12+4\lfloor\log_2 n\rfloor$ for positive $n$. The formal sublinear bound absorbs the remaining polynomial factor into the exponent.

## 8. Proof map and limitations

| Lean declaration | Scope |
| --- | --- |
| [Outlet.fork](OutletShift.lean) | Two obstructions away from sites where the cut rule can change |
| [Outlet.both_counts](OutletVolume.lean) | The support bound on an abstract family |
| [Outlet.license_inter](OutletMeet.lean) | The local intersection step |
| [Outlet.prepare_pair](OutletPair.lean) | Two maximal families on one compatible mesh |
| [Outlet.safe_output and Outlet.kept_pins](OutletOutput.lean) | No new word and all marked slices retained |
| [Outlet.thin_model](OutletModel.lean) | The two polygonal descriptions before encoding as walls |
| [Outlet.bound](OutletBudget.lean) | Theorem 1 for open and closed planar realizations |
| [Outlet.base and Outlet.ratio](OutletBound.lean) | The integer logarithm formula and a rational exponent bound |
| [Outlet.sublinear_words](OutletBound.lean) | Base two with sublinear exponent overhead for sparse codebooks under local intersection closure |

All bounds count inequalities with real coefficients. The proofs use classical choice and give no coefficient bit bound. The numerical base follows from the integer estimate by ordinary logarithm identities. The formal statements specify the exact integer bounds. See the [verification guide](README.md) and [kernel replay log](ProjectReplay.log).

The exponent loss in Section 5 concerns the supports over exceptional positions. A bound on the number of those positions by itself does not bound the number of their supports. Separately, Section 6 would require a replacement for Lemma 3 in the absence of local intersection closure. Neither difficulty is resolved by the unconditional base-three argument alone. These notes and the formalization were prepared with AI assistance. No claim of priority or peer review is made.
