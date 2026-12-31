# Retaining selected comparisons in planar convex codes

[Realization theorem](TraceBudget.lean) · [Rates and selection](TraceBound.lean) · [Geometric argument](TraceShift.lean) · [Counting](TraceMass.lean)

## 1. Which intersections are needed?

Consider a code $\mathcal C\subseteq 2^{[n]}$ containing the empty word. A planar realization consists of $n$ convex sets in the plane whose membership patterns are exactly $\mathcal C$. We consider the all-open and all-closed models separately. Cost is the sum of the numbers of defining affine inequalities over the labels, strict for open regions and weak for closed regions. Our output is bounded, with empty and degenerate regions allowed as in the [preceding paper](Outlet.md).

Call $(A,B)$ a **defective pair** if

* $A,B$ belong to $\mathcal C$ and are both contained in a word of $\mathcal C$,
* $A\cap B$ does not belong to $\mathcal C$.

These are ordered pairs. Choose a set $E\subseteq[n]$ meeting $A\setminus B$ for every defective pair. We write $e=|E|$ and $w=|\mathcal C|$. In particular one may take $e$ at most the number of defective pairs. It can be much smaller.

For a word $A$, call $A\cap E$ its trace on $E$. The condition on $E$ is equivalent to the following statement.

> If two words lie in a common word and their traces on $E$ are comparable by inclusion, their intersection belongs to $\mathcal C$.

Indeed, failure to meet $A\setminus B$ means exactly that the trace of $A$ is contained in the trace of $B$. Both orientations are tested. In Lean these statements are [TraceCut.hits and TraceCut.choose_E](TraceBound.lean). Taking $E=\varnothing$ recovers local intersection closure. Taking $E=[n]$ always works.

**Theorem 1.** Suppose the code has a planar realization in the chosen model. Let $m,t$ be nonnegative integers with

$$
3(w+2n)\le m,\qquad 3^n\le 3^t m .
$$

Put
$$
\begin{aligned}
k&=2n+3n^2,\\
U&=n(n+1)(1+3(n+1)k)2^t m+2^n k,\\
B&=n[8+12(m+2U)].
\end{aligned}
$$

There is a bounded polygonal realization of cost at most $2^e B$ in the same model. In the closed case the output sets can also be taken inside the given sets. See [TraceCut.result](TraceBudget.lean).

**Corollary 2.** In either model one has the bound
$$
13628\,n^6\, 2^{n+(n-\lfloor\log_3(2^n)\rfloor)+e}.
$$
If $w=2^{o(n)}$ and $e=o(n)$ along a family of codes, the bound in Theorem 1 gives $2^{n+o(n)}$ for that family. In particular this applies when the number of defective pairs is $o(n)$. There is no condition on the size of the largest word in these statements.

For the first bound take $m=9\cdot2^n$ and $t=n-\lfloor\log_3(2^n)\rfloor$. For the second one can take $t=n$ and $m=3(w+2n)$ directly in Theorem 1. The formal [integer estimates](TraceBound.lean) absorb polynomial factors using integer logarithms.

The $2^e$ factor may erase the improvement over the [unconditional bound](Restore.md). Both bounds are available, and one can use the smaller. We do not deduce an unrestricted base of two.

### An example outside local intersection closure

Let $W$ consist of $n-3$ labels, $n\ge4$, and let $i,j,k$ be the remaining labels. Consider
$$
\varnothing,\quad W\cup\{i\},\quad W\cup\{j\},\quad W\cup\{i,j\},\quad \{k\}.
$$
For an open realization assign $(0,3)\times(0,1)$ to each label of $W$, use $(0,2)\times(0,1)$ and $(1,3)\times(0,1)$ for $i,j$, and use $(4,5)\times(0,1)$ for $k$. Taking all the corresponding closed rectangles realizes the same code in the closed model. The intersection $W$ is missing although the two words giving it have a common upper word. The set $E=\{i,j\}$ works for all $n$. The largest word has size $n-1$. This elementary example illustrates the scope of the hypothesis. Its small realization is immediate from the rectangles.

## 2. The geometric modification

We use the [geometric setup](Outlet.md#2-from-planar-geometry-to-legal-cuts) of the preceding proof. We recall the parts that enter here. After clipping and a preliminary subdivision, $F_i,G_i$ are continuous convex piecewise affine functions on the projection interval of label $i$. They describe its lower and negative upper boundaries. The original slices are exact at a finite set $T$ of abscissas including witnesses for all words. The enlarged set $R$ of $T$ and its immediate neighbors on the initial mesh has size at most $m$. There is a set $D$ of size at most $k$ including domain endpoints and points that preserve both signs of all sums $F_i+G_j$ when taking convex majorants fixed there.

At an abscissa $x$, a cut of a family $u$ selects a subset of labels with all selected active values strictly below the omitted active values. The row of label $i$ is the set of active labels $j$ with $F_i(x)+G_j(x)<0$ in the open model or $\le0$ in the closed model. A cut separating two active labels with the same row must give a codeword on intersection with that row. We call this condition licensing. The analogous convention applies on the opposite side.

Use the previous rules for convex majorants $u$ of $F$, including licensing away from $D$, weak order at $T$ and the old cuts on the small open gaps of $R$ abutting $T$. Add the following rule at **every** abscissa for every cut $A$ of $u$.

$$
i,j\in E,\quad i\in A,\quad j\notin A,\quad i,j\text{ active}
\ \Longrightarrow\ F_i(x)<F_j(x).
$$

The original family satisfies the rule. It is a predicate on $x$ and $A$. Consequently the same chain argument gives a pointwise maximal family. The additional predicate is constant on open gaps of the preliminary mesh because the old orders are constant there. Refine by this mesh when applying the chord argument. We get a common finite mesh $s$ on which both maximal families are affine between consecutive samples. Its size does not enter the final bound. The extra rule can change frequently, so its change points cannot simply be counted in $R$. See [TraceMeet](TraceMeet.lean) and [TracePair](TracePair.lean).

### Why the selected comparisons suffice

At any fixed $x$, the traces of two cuts obeying the extra rule are comparable after restriction to the same row. Otherwise two active labels of $E$ witness opposite strict comparisons of their old heights. This applies in particular to an old cut and a cut of $u$.

During restoration of witnesses the only use of local intersection closure in the earlier construction was the following step. Given two licensed, row-ordered cuts $A,B$, suppose their intersection splits a row $P$. If one of the two cuts already gives the desired word on $P$, we are done. Otherwise both $A\cap P$ and $B\cap P$ are words contained in a common word, by the row argument of [Lemma 3](Outlet.md#2-from-planar-geometry-to-legal-cuts). Their traces are comparable by the preceding paragraph. The assumption on $E$ supplies the desired intersection. This proves [TraceCut.combine_cuts](TraceMeet.lean).

Thus the same small profile perturbation and maximum with the old boundaries preserve licensing away from marked positions and their adjoining gaps. At those positions the old order argument still applies. The protected cross comparisons and the simultaneous threshold argument then preserve the code exactly. See [TraceOutput](TraceOutput.lean).

## 3. An alternative at an exposed position

Choose a regular slope $p$, so that sample heights $u_i(x)-px$ at distinct abscissas are unequal even across labels. The pair $(A,x)$ is exposed if its tilted minimum over labels in $A$ and their samples is attained at $x$ for such a slope. Let $i$ attain the minimum. An obstruction is a label tied with $i$ there which goes strictly below the supporting line at another sample.

**Lemma 3.** Outside $D$ there is an obstruction. Outside $D\cup R$ either an obstruction belongs to $E$ or there are at least two distinct obstructions.

*Proof.* As in the [local lifting argument](Outlet.md#4-two-obstructions-at-unmarked-sites), take the maximum of each tied nonobstructing graph with a common parallel line slightly above the supporting line. The change is confined to a neighborhood in which the active labels and the old strict comparisons of the maximal graphs at $x$ persist. The line remains below all graphs strictly higher than the tied group at $x$.

Suppose a new separation between two labels of $E$ has appeared at a nearby point. A raised omitted graph must have overtaken a selected graph. The latter is in the tied group at $x$ by the strict comparisons and the bound on the lifting line. It cannot itself be one of the graphs being raised, since those all reach at least the same line. Hence it is an obstruction in $E$. If there is no such obstruction, every new comparison on $E$ already held for the maximal functions at that nearby point. The corresponding old comparison follows by applying the extra rule to the cut just below the omitted value.

If there is no obstruction, the simultaneous lift creates no new cuts and respects all marked orders. If there is a single obstruction outside $E$ and $x$ is outside $D\cup R$, any new cut selects just this obstruction among the tied labels. Such a cut already occurs arbitrarily near $x$ in the direction of a strict dip, so the locally constant part of the rules allows it. The extra rule holds by the preceding paragraph even where the old orders have changed. Each case contradicts maximality. $\square$

The formal proof is [TraceCut.protected_test, stalled and fork](TraceShift.lean). The argument uses local constancy only for the original licensing and corridor conditions.

## 4. Counting the added information

Write $N$ for the exposed pairs. Replace a pair $(A,x)$ by the triples
$$
(A,x,B),\qquad B\subseteq A\cap E .
$$
Each carries at most $e$ bits of information. At a position outside $D\cup R$, route **two** messages indexed by a bit $b$ from each triple.

1. If there is an obstruction $j\in E$, use it for both messages.
2. Otherwise use two distinct obstructions, one per message.

The new support is $A'=A\cup\{j\}$. Its new position $y$ is the unique abscissa minimizing the tilt of $j$. The obstruction implies $j\notin A$ and the new pair is exposed. Add $j$ to $B$ precisely when $j\in E$ and $b=1$. Attach the bit recording whether $x<y$ to the target triple.

The target and the side bit recover $j,A,x$ by the [incoming edge uniqueness argument](Outlet.md#5-counting-supports-with-and-without-colors). Removing $j$ from the stored subset recovers $B$. If $j\in E$, membership of $j$ in the stored subset recovers $b$. Otherwise the choice of the two distinct obstructions recovers $b$. Thus the routing is injective. All targets have nonsingleton supports. See [TraceSend](TraceSend.lean).

Let $M$ be the set of triples, $M_1$ the ones with singleton support and $M_*$ the ones over $D\cup R$. We have
$$
2(|M|-|M_*|)\le 2(|M|-|M_1|).
$$
Every distinct singleton corner position contributes at least one element of $M_1$. With $N_R$ denoting the exposed pairs over $R$, their number is therefore bounded by
$$
|M_1|\le |M_*|\le 2^e\big[|N_R|+2^n|D|\big].
$$

For the remaining estimate, the existence of one obstruction off $D$ is enough. The two-color volume and grouping of supports in the preceding proof give
$$
|N_R|\le n(n+1)\left[2^t |R|+3(2/3)^t(n+1)3^n |D|\right].
$$
Together these give a cost of at most $2^e U$ singleton corner positions per side. This is [TraceCut.priced](TraceMass.lean).

## 5. From the count to the realization

Take the union of $R$ and the two sets of singleton corner positions, then add immediate neighbors on the fine mesh. Its size is at most $3(m+2\cdot 2^e U)$. The earlier contact and chord argument describes each output region by intersecting two polygonal regions on this mesh. Each of those uses at most four inequalities plus twice the mesh size. Summing over labels gives at most
$$
n[8+12(m+2\cdot2^e U)]\le 2^e B .
$$

The Lean proof passes through [TraceCut.thin](TraceModel.lean), [TraceCut.code and TraceCut.result](TraceBudget.lean), and [TraceCut.general_rate, TraceCut.sparse and TraceCut.sparse_defects](TraceBound.lean). The conclusion is existential and concerns the number of real affine inequalities. No bound on coefficient bit lengths or algorithm for finding an optimal detecting set is claimed.

See the [verification instructions](README.md) and [joint kernel replay](ProjectReplay.log). These notes and the formalization were prepared with AI assistance. No claim of priority or peer review is made.
