# Distinct local membership columns and polygonal realizations of planar convex codes

[Main theorems](ColumnBound.lean) · [Cost of a realization](ColumnBudget.lean) · [Distinct obstructions](ColumnLift.lean) · [Representative systems](ColumnTransfer.lean)

## 1. Results

Let $\mathcal C\subseteq 2^{[n]}$ contain the empty word. A realization is an indexed family of convex sets in $\mathbb R^2$ whose exact membership patterns are the words of $\mathcal C$. We consider the open and closed models separately. Empty regions are allowed. The closed model permits lower-dimensional regions. We measure cost by the total number of affine inequalities describing bounded polygonal regions, strict in the open model and weak in the closed model.

For $M\in\mathcal C$ and $i\in M$ define the **column**
$$
s_M(i)=\{W\in\mathcal C:W\subseteq M,\ i\in W\}.
$$
This is a column of the incidence matrix with rows given by the words contained in $M$ and columns indexed by $M$, represented as a set of rows. Define
$$
r=\max_{M\in\mathcal C}|\{s_M(i):i\in M\}|.
$$
It suffices to take the maximum over maximal words. In fact, if $M\subseteq N$ then every distinction between two labels in the smaller matrix persists in the larger one. The same holds with the labels restricted to any fixed set $E$.

**Theorem 1.** If the code is realizable in one of the two models, then it has a realization in that model of cost at most
$$
836\,n^4\,3^r.
$$
In addition,
$$
|\mathcal C|\le 1+2(2n+3n^2)n\,2^r.
$$
No condition on intersections of codewords is required. In particular $3^r\le2^{n+o(n)}$ suffices to obtain a bound of $2^{n+o(n)}$ on the cost.

We give a second bound under the [selected-comparisons condition](Trace.md). Choose $E\subseteq[n]$ such that whenever $A,B,M\in\mathcal C$ satisfy $A\cup B\subseteq M$ and $A\cap B\notin\mathcal C$, one has $(A\setminus B)\cap E\ne\varnothing$. Set
$$
z=\max_{M\in\mathcal C}|\{s_M(i):i\in M\cap E\}|.
$$

**Theorem 2.** Under these hypotheses the cost is at most
$$
123000\,n^{10}\,2^{r+(r-\lfloor\log_3(2^r)\rfloor)+z}.
$$
Consequently $204r+149z\le149(n+o(n))$ suffices for a bound of $2^{n+o(n)}$. If each maximal word contains an intersection-closed family of codewords, we may take $E=\varnothing$ and $z=0$. Then $100r\le73n$ suffices.

The earlier [overlap bound](Reach.md) counts labels in the largest word. Here we count distinct columns, which may be substantially fewer even when all labels have different global membership patterns. The formal results [Columns.free, free_limit, rate, ratio and limit](ColumnBound.lean) allow upper bounds on the parameters. We require $r\le n$ when using Theorem 2. In both theorems a closed realization may be replaced by one contained in the input sets.

## 2. An example with almost complete overlap

Let $n=2h+2$, $h\ge2$. Use two groups $A$ and $B$ of $h$ labels and two further labels $L,R$. We give horizontal intervals and take their products with a common vertical interval of positive length. For the open model take open intervals throughout. For the closed model use their closures.

| Label | Horizontal interval |
| --- | --- |
| $A_i$, $1\le i\le h$ | $(0,2+i)$ |
| $B_i$, $1\le i\le h$ | $(-1-i,1)$ |
| $L$ | $(-2-h,-1)$ |
| $R$ | $(2,3+h)$ |

All horizontal endpoints at which some intervals begin are distinct from the endpoints at which any interval ends. Thus both models give the same code. Its maximal words are $A\cup B$, $A\cup\{R\}$ and $B\cup\{L\}$. In the first matrix the only rows are $\varnothing,A,B,A\cup B$. The two other matrices have $h+1$ distinct columns each, as seen by the successive departures or arrivals. All labels are globally distinguishable. The largest word has size $n-2$, while $r=h+1=n/2$. The intersection of $A$ with $(A\setminus\{A_1\})\cup\{R\}$ is missing although both words lie in $A\cup\{R\}$. Theorem 1 applies. The example illustrates the distinction between the parameters. Its simple realization is already explicit.

## 3. Counting words

Use the [probe construction](Reach.md#2-a-small-family-covering-all-words) on a bounded realization. Unbounded inputs can first be clipped around a finite list of witnesses. There are at most $2kn$ packets with $k=2n+3n^2$ such that every nonempty word lies in a packet and each packet lies in some word. For one packet contained in $M$, a codeword $W$ lying in that packet is determined by the set of columns $s_M(i)$ of its elements. Indeed membership in $W$ is constant within each column class. Thus the packet covers at most $2^r$ words. Including the empty word gives the second assertion of Theorem 1. See [Columns.words_in and name_bound](ColumnWords.lean).

## 4. Equal columns give identical graphs on a slab

We use the [maximal construction](Outlet.md) with the [additional tests on $E$](Trace.md). For Theorem 1 take $E=[n]$, which always satisfies the condition. For clarity we recall the properties needed here.

A preliminary polygonal interpolation preserves the code and gives continuous convex lower and negative upper functions $F_i,G_i$ on the closed projection intervals. Write $\triangleleft$ for $<$ in the open model and $\le$ in the closed one. The actual domain test in the open model excludes projection endpoints. At an interior abscissa $x$ call the labels defined there active, and put
$$
R_i(x)=\{j\text{ active}: F_i(x)+G_j(x)\triangleleft 0\}.
$$
A set $D$ of at most $k$ pins, including the projection endpoints, ensures that the active labels and their rows $R_i$ are constant throughout every open gap $(a,b)$ of $D$. Every active label belongs to its own row there. The two maximal families $u,v$ are convex majorants of $F,G$, fixed at the pins and preserving both signs of every cross comparison. They are affine on the gaps of one finite mesh $s$ containing $D$. There is a set of marks $R$ of size at most $3(|\mathcal C|+2n)$ used to retain the original witnesses.

A cut of $u$ at $x$ is a set $A$ such that the selected active values are strictly below the omitted active values. For every such cut, if $j$ is selected and $\ell$ omitted, both active, then $R_\ell\subseteq R_j$. If their rows coincide, $A\cap R_j$ must be a word. This is the licensing constraint. The symmetric assertions hold for $v$.

Fix one open gap and an active label $i$. Define
$$
B=\{j\text{ active}: R_j=R_i\},\qquad P=\{j\in R_i:R_i\subseteq R_j\}.
$$
These sets are constant on the gap. Since $j\in R_j$, we have $B\subseteq P$. All labels in $P$ occur together in some word $M$. Indeed every lower height in $P$ passes the cross comparison with every negative upper height in $P$, and taking finite extrema gives a common vertical point.

Suppose $j,\ell\in B$ and $u_j(y)<u_\ell(y)$ at an interior position $y$. Take the cut immediately below $u_\ell(y)$. Then $A\cap R_j$ is a word, contains $j$ and omits $\ell$. Moreover every selected active label $k$ satisfies $R_\ell\subseteq R_k$. Thus $A\cap R_j\subseteq P\subseteq M$, and this word distinguishes the two columns in the matrix of $M$. The contrapositive and continuity give
$$
j,\ell\in B,\quad s_M(j)=s_M(\ell)
\quad\Longrightarrow\quad u_j=u_\ell\quad\text{on }[a,b].
$$
Both labels are defined at both endpoints. We used the same word $M$ across the entire gap. The corresponding Lean declarations are [Columns.compare and equal_graphs](ColumnGeometry.lean).

## 5. Why two obstructions survive the identification

For a slope $p$ consider the tilted values $u_j(y)-py$ on the samples of each label. Regular means that tilted sample values at different abscissas are unequal, even across labels. A support $A$ is exposed at $x$ when its minimum tilted value is attained there at a regular slope. Let $i$ attain this minimum. An obstruction is a label tied at $x$ with $i$ whose tilted value is strictly smaller elsewhere.

The previous [branching argument](Trace.md#3-an-alternative-at-an-exposed-position) gives an obstruction off $D$, and either an obstruction belonging to $E$ or two different labels as obstructions off $D\cup R$. For a representative system one needs the two to represent different functions.

**Lemma 3.** At every such exposure off $D\cup R$, either an obstruction belongs to $E$, or there are two obstructions whose graphs differ in every neighborhood of $x$.

*Proof.* Suppose all obstructions lie outside $E$ and agree on a neighborhood. Since there are only finitely many labels, a single neighborhood works for all of them. Each remaining graph tied at $(x,u_i(x))$ lies strictly above the supporting line away from $x$ by regularity and linear interpolation. Take its maximum with a parallel line raised by a small common positive amount. The operation can be confined to the chosen neighborhood, with all strict comparisons at $x$ unchanged between distinct height levels nearby. The raising line stays below all graphs higher at $x$. The new cuts still satisfy the tests on $E$ by [TraceCut.protected_test](TraceShift.lean). The other rules on cuts are locally constant here.

If a cut is new, a raised omitted graph must have overtaken a selected graph. The latter belongs to the tied group and has not been raised. The cut therefore contains an obstruction. Because all obstructions agree near $x$, it contains them all. It omits every rising member of the group since all those graphs reach at least the raising line. Each lower level at $x$ is selected and each higher level is omitted. This cut already occurred before the operation at a nearby point on the side where one obstruction dips below the supporting line. All obstructions dip there together. The new cut is allowed, contrary to maximality since $u_i(x)$ increases. This proves the lemma. $\square$

The proof in [ColumnLift](ColumnLift.lean) treats all members of the resisting class at once. Merely choosing two distinct labels before passing to representatives would not justify the conclusion.

## 6. Restriction and counting

Choose one representative of each column on $B$, insisting that the label whose corners we are counting is included. Let $S$ be that set of representatives. Mark a representative if its column occurs among labels of $M\cap E$, regardless of whether the representative belongs to $E$. We have $|S|\le r$ and at most $z$ marked representatives. We work with the samples in $s\cap[a,b]$.

The proof of [Columns.transfer](ColumnTransfer.lean) starts with any exposure on the representatives at an interior sample and slope $p$. Perturb $p$ to a slope $p'$ regular for the full set of samples and preserving all strict comparisons of tilted heights at $p$. The winning label still minimizes its own tilted heights over its entire domain. A strict dip beyond either endpoint would imply a strict dip at that endpoint by convexity, contrary to restricted regularity and the preserved comparisons.

Apply the full obstruction property to this singleton at $p'$. Every obstruction belongs to $B$ by the preserved cross tests and the constancy of rows on the gap. A strict dip outside the interval yields one at an endpoint. Its representative has the same height there and at $x$ by Section 4. The dip is strict also at $p$, since the samples at both abscissas on the representative are in the restricted system. Equality at $p$ is ruled out by regularity and the opposite order would persist at $p'$. An obstruction in $E$ yields a marked representative. Two obstructions given by Lemma 3 cannot have the same representative because they would then agree throughout $[a,b]$. This gives both alternatives on the representative family. The only protected positions needed in the restricted system are $a,b$.

Take an integer $m\ge3(|\mathcal C|+2n)$. The following two estimates apply to the number of distinct singleton corner positions of the label being counted in the open gap.

1. The [one-obstruction estimate](ExpCharge.lean) gives $V=2\cdot 3^r$. Each representative is absent or present with one bit, and the two endpoints supply the factor two.
2. For $t\ge0$ with $3^r\le3^t m$, the [partial-coloring estimate](TraceMass.lean) gives
$$
V=\left[r(r+1)(1+6(r+1))\,2^t m + 2\cdot 2^r\right]2^z.
$$
The full list of exceptional marks can be used in this estimate. Its size is at most $m$.

For both choices there are at most $k$ gaps per label because all domain endpoints belong to $D$. Including protected abscissas, there are at most $U=nk(1+V)$ corner positions per side. See [Columns.in_band and all_labels](ColumnCount.lean).

## 7. Recovering the two models

The representative systems have been used only to count. We retain **all** the original labels in the geometric construction. The [witness restoration](TraceOutput.lean) uses a common convex profile with small changes at the witness marks, followed by the maximum with the original graphs. The extra comparisons on $E$ ensure that the needed intersections are legal. For Theorem 1 this is automatic because $E=[n]$. Both sides use the same mesh, formed from the marks, corners and their immediate neighbors. The bound on its cardinality is $3(m+2U)$. Each region can be described by combining two polygonal systems on that mesh. The total cost is at most
$$
n[8+12(m+2U)] .
$$

For $n>0$ take $m=3[1+2kn\,2^r+2n]$, so $m\le39n^3 2^r$ and $k\le 5n^2$. With the first estimate $U\le15n^3 3^r$, and the displayed cost is at most $836n^4 3^r$. With the second, we may enlarge $m$ to $39n^3 2^r$ and use $t=r-\lfloor\log_3(2^r)\rfloor$. The [earlier arithmetic](ReachScale.lean) gives Theorem 2. The sufficient rational condition uses $3^{94}\le 2^{149}$. The zero-label case has zero cost.

Both implications from an input realization to polygonal output and both integer bounds are proved in Lean. The example in Section 2 is included for illustration. These are existence theorems for real affine inequalities, without a bit-complexity bound. In general $r$ can equal $n$, and the unrestricted base-two upper bound remains open in this work. See the [verification guide](README.md) and [joint replay](ProjectReplay.log). These notes and the formalization were prepared with AI assistance. No claim of priority or peer review is made.
