# Local overlap and the cost of selected comparisons in planar convex codes

[Main statements](ReachBound.lean) · [Geometric realization](ReachBudget.lean) · [Restricting supports](ReachRestrict.lean) · [Word count](ReachWords.lean)

## 1. A depth estimate for both planar models

Let $\mathcal C\subseteq 2^{[n]}$ be a code containing $\varnothing$. A realization consists of convex sets in $\mathbb R^2$ indexed by $[n]$. The labels containing an individual point form a word, and the collection of these words must be exactly $\mathcal C$. In the open model all sets are open. In the closed model all are closed and lower-dimensional regions are permitted. Empty regions are allowed. The cost of polygonal output is the total number of affine inequalities describing the regions, strict for the open model and weak for the closed model.

Choose a set of labels $E$ such that the following implication holds.

$$
A,B,M\in\mathcal C,\quad A\cup B\subseteq M,\quad A\cap E\subseteq B
\quad\Longrightarrow\quad A\cap B\in\mathcal C .
$$

Equivalently, $E$ meets $A\setminus B$ for each ordered pair of words contained in a common word and missing its intersection. This is the [selected-comparisons condition](Trace.md). The case $E=\varnothing$ is **local intersection closure**, meaning that each maximal word contains an intersection-closed family of codewords.

Use parameters $d,z$ such that

$$
|W|\le d\le n,\qquad |W\cap E|\le z \quad(W\in\mathcal C).
$$

The first bound controls simultaneous overlap. The second counts only the chosen labels that can occur together. Neither the total number of words nor the global size of $E$ needs to be small.

**Theorem 1.** Suppose a code as above is realizable in the chosen planar model. It has a bounded polygonal realization in that model of cost at most

$$
123000\,n^{10}\, 2^{\,d+(d-\lfloor\log_3(2^d)\rfloor)+z}.
$$

In the closed case the new sets can be required to lie inside the original sets. The two model implications are separate. The theorem does not require a simultaneous open and closed realization.

**Corollary 2.** An upper bound of $2^{n+o(n)}$ holds uniformly under
$$
204d +149z \le 149(n+o(n)).
$$
In particular, local intersection closure and $100d\le73n$ suffice. The exact integer logarithm bound gives the asymptotic threshold $d/n\le 1/(2-\log_3 2)$ for this method when $z=0$, allowing an additional sublinear error in the numerator. The rational sufficient condition above and its uniform version are formalized in [Reach.ratio, Reach.ratio_73 and Reach.limit](ReachBound.lean).

The [unrestricted depth estimate](Restore.md) uses $3^d$ and already yields base two for $3^d\le 2^{n+o(n)}$. Here the overlap range extends further under an assumption on the intersections. There is no unconditional conclusion at depth $0.73n$ from these arguments.

## 2. A small family covering all words

We give the argument for open and closed regions together. First clip to a common ball, preserving a representative of each word in its interior. Use the open or closed ball as appropriate. Boundedness of the closures follows, and the only potential extra word is $\varnothing$. Write $F_i,G_i$ for the lower boundary and negative upper boundary of the resulting region on its closed projection interval $[l_i,r_i]$. A reversed interval represents an empty region. Write $\triangleleft$ for $<$ or $\le$ according to the model. At an abscissa $x$ the membership test uses the projection condition and
$$
F_i(x)\triangleleft y,\qquad G_i(x)\triangleleft -y.
$$
The projection condition is strict in the open model.

Set
$$
R_i(x)=\{j:x\in [l_j,r_j],\ F_i(x)+G_j(x)\triangleleft0\}.
$$
The [pinning argument](OutletPins.lean) gives a set $D$ of size at most $k=2n+3n^2$ including all projection endpoints, such that on an open gap of $D$ the rows of the labels present on the gap are constant. Keep each point of $D$ and one midpoint in each bounded gap. There are at most $2k$ such probes. Every abscissa carrying a nonempty word can be moved to a probe without changing the projection tests or these rows.

For each probe $x$ and label $i$ define
$$
P(x,i)=\{j:j\text{ passes the projection test at }x,\quad
          j\in R_i(x),\ R_i(x)\subseteq R_j(x)\}.
$$
All these labels can be present simultaneously. For any two of them, the lower boundary of the first passes the cross test against the negative upper boundary of the second. Taking finite extrema gives a common height. In particular $|P(x,i)|\le d$.

For a nonempty word $W$ first work at one of its actual points. Choose $i\in W$ with largest lower boundary there. Then each $j\in W$ belongs to $R_i$, and $R_i\subseteq R_j$ by the choice of $i$. Passing to the associated probe retains those inclusions. Consequently $W$ is a subset of some $P(x,i)$. Counting subsets and the empty word gives
$$
w=|\mathcal C|\le 1+2kn\,2^d.
$$
This is [Reach.name_bound](ReachWords.lean) followed by [Reach.at_most](ReachBudget.lean). Retaining the projection test in $P(x,i)$ is important for open regions at projection endpoints.

## 3. Restricting the branching argument to one band

We recall the construction from [the branching proof](Outlet.md) and [its extension to selected comparisons](Trace.md). A first interpolation on a finite mesh preserves an exact slice for each word. In [Reach.setup](ReachStart.lean) we include a preliminary set of pins in this mesh. This keeps both cross signs and, in particular, the nonempty interior fibers needed below. The cost will be independent of that mesh. From now on use $F,G$ for these interpolated functions and use a new pin set $D$ of the same size bound for them.

Let $T$ consist of the witness abscissas and domain endpoints and $R$ of these points and their immediate neighbors on the initial mesh. Thus $|R|\le3(w+2n)$. Apply the maximal construction with selected comparisons to obtain convex majorants $u,v$ affine on the gaps of a common fine mesh $s$ containing $D\cup R$. A cut consists of the labels below a threshold, with strict separation of the two parts on the active labels. At an ordinary position a cut splitting a row must give a codeword on intersection with that row. Among labels of $E$ every strict separation must respect the old order. Marked positions and their incident gaps carry the additional witness rules of the preceding proofs.

For a lower graph and a position $x$ strictly inside a gap $(a,b)$ of $D$, define the band of $i$ to be
$$
A=\{j:x\in[l_j,r_j],\ R_j(x)=R_i(x)\}.
$$
Assume $i$ is active. Each label in $A$ passes its own cross test because it has a nonempty vertical fiber there. The band is contained in $P(x,i)$, defined by the same formula as above also away from the probes. Hence $|A|\le d$ and $|A\cap E|\le z$. All labels in the band are defined on $[a,b]$. A label tied in height with one of them at any interior sample belongs to the band, since the protected cross signs imply equality of rows there, and the rows are constant on the gap. See [Reach.group_band and Reach.cap_from_code](ReachCount.lean).

### Localizing an obstruction

Call a slope regular for a sampled family if tilted heights $u_j(y)-py$ at distinct abscissas never coincide, even on different labels. A support and position are exposed if some label in the support realizes the minimum tilted height of the support there for some regular slope. An obstruction is a tied label whose tilted height is strictly smaller at another sample.

Off $D$ every exposed pair has an obstruction. Off $D\cup R$ there are two distinct obstructions or one in $E$. We need the same alternatives using **only** the labels of $A$, samples in $s\cap[a,b]$ and the protected set $\{a,b\}$.

Take an exposure in the restricted family at $a<x<b$ with winning label $j$. Its slope $p$ might fail to be regular for the full family. Perturb it to a globally regular slope $p'$ preserving all the strict comparisons between sampled tilted values at $p$. The label $j$ still wins on its own restricted samples, by restricted regularity. It also wins on all its samples. A smaller value outside the interval would yield a smaller value at the intervening endpoint by convexity. We now use the global alternatives for the singleton $\{j\}$ at $p'$.

Each resulting obstruction lies in $A$ by the tie property. If it dips outside $[a,b]$, convexity gives a strict dip also at the intervening endpoint. The resulting dip inside $[a,b]$ is strict at $p$ too. Both samples belong to the restricted system, so equality at $p$ is excluded and a strict comparison in the other direction would have been preserved at $p'$. Distinct labels stay distinct, and any chosen label remains in $A\cap E$. This proves [Reach.transfer and Reach.localized](ReachRestrict.lean).

The argument uses neither a common choice of slope across different supports nor a bound on the number of samples in the initial mesh.

## 4. Counting and restoring the code

Take integers $m,t\ge0$ such that $3(w+2n)\le m$ and $3^d\le3^t m$. In the restricted system there are just two protected endpoints. Apply [the partial coloring count](TraceMass.lean) to this system. It bounds the number of distinct singleton corner positions of any one label in the open gap by
$$
V=\Big[d(d+1)(1+6(d+1))\,2^t m+2\cdot 2^d\Big]\,2^z.
$$
Indeed we can use the full $R$ as a list of exceptional positions while restricting the sampled family. Only the upper bound on its size is used. Every interior singleton corner of an individual original label remains a corner of the restricted family after perturbing the slope if necessary. There are at most $k$ open gaps relevant to a label, as its endpoints lie in $D$. Summing over labels and including the protected positions gives at most
$$
U=nk(1+V)
$$
distinct corner positions on one side. The same argument applies on the opposite side.

Apply the [profile and maximum construction](TraceOutput.lean). It recovers the strict separations at marked positions. Away from those positions and their adjoining gaps, only intersections of cuts comparable on the chosen labels are required. The hypothesis on $E$ ensures they remain legal. Both cross signs are preserved. The new mesh consists of $R$, the singleton corners of both maximal families, and immediate neighbors of this union on the fine mesh. Each output region is described by the intersection of two polygonal descriptions on the new mesh. The [model and encoding arguments](ReachModel.lean) give a total cost of at most
$$
B=n[8+12(m+2U)].
$$
This estimate is [Reach.result](ReachBudget.lean), which also permits replacing $w$ in the hypothesis on $m$ by the bound of Section 2.

## 5. Choosing the parameters

For $n\ge1$, take $m=39n^3 2^d$ and $t=d-\lfloor\log_3(2^d)\rfloor$. The word bound of Section 2 and $k\le5n^2$ give $3(w+2n)\le m$. The integer logarithm gives $3^d\le3^t m$. More generally, if $w\le2^a$ one can instead take $m=39n^3 2^a$ with $d\le a+t$ and $3^d\le3^t 2^a$. In either case use $a=d$ for the depth-only choice or the stated $a$ for the second choice. With $Z=2^{a+t+z}$ we have
$$
V\le1016 n^6 Z,\qquad U\le5085 n^9 Z,\qquad B\le123000 n^{10} Z.
$$
The zero-label case has cost zero. See [Reach.simplify and Reach.trade](ReachScale.lean).

For the explicit rational condition, $3^{94}\le2^{149}$ permits $t=d-\lfloor94d/149\rfloor$. Then $d+t+z=\lceil204d/149\rceil+z$. If $204d+149z\le149(n+r)$ then $d+t+z\le n+r$. The [formal exponent estimate](ReachBound.lean) bounds the remaining factor by $2^{4(12+4\lfloor\log_2 n\rfloor)}$ for positive $n$ and proves that the added exponent is sublinear. This gives Corollary 2.

The argument is existential. It bounds real affine inequalities and does not bound coefficient bit lengths. All exponential rates stated as exact integer bounds and the sublinear sufficient conditions are proved in Lean. The real logarithm description of the threshold follows by elementary conversion. See [verification instructions](README.md) and the [joint kernel replay](ProjectReplay.log). These notes and the formalization were prepared with AI assistance. No claim of priority or peer review is made.
