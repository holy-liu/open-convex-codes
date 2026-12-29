# Counting the distinct rows and columns of the exact compiler

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[SlotWindow](SlotWindow.lean) · [IdentityBlock](IdentityBlock.lean) · [Construction](Generation.md) · [Incidence reduction](PresentationCost.md)

## Statement

Use the full ordered emitter $G$ and its normalized form $T$ from the [generation theorem](Generation.md). For a finite table $p$, let $c(p)$ be the number of distinct incidence columns and $r(p)$ the number of distinct **nonempty** words. These counts are invariant under permuting labels and repeating rows or columns. Merging duplicate columns cannot merge two distinct words, since the preimage operation along the label quotient is injective.

Let $b$ be the fixed padding coordinate, $e=\operatorname{pair}(j,b)$ and $N=e+1$. The full table has $A+12N$ labels for a fixed $A$. The following estimates hold even when the forbidden-prefix class is empty.

**Theorem.** There is a fixed finite $C$ for which, simultaneously for every $j$,

$$
 N\le r(T(j))\le CN,\qquad N\le c(T(j))\le A+12N.
$$

There is an $N$ by $N$ identity submatrix of the incidence relation of $T(j)$. The ordered emitter $G$ is one-to-one.

The formal statements are `ExactCompiler.generate_size`, `generate_injective` and `tidy_size`. The proof uses the same $A,b$ throughout. For $j\ge b$ the pairing is $j^2+j+b$. Thus these are matching quadratic orders of growth in the **integer** $j$. The estimates concern the number of distinct rows and columns. They do not give a polynomial time bound in the bit length of the input, or a bound on the number of repeated rows printed before normalization.

## 1. A short interval of changes

The chart reads a fixed main word and $e+1$ slots. A slot has three choices of coordinate transformation and four choices of shift. Each of these twelve bits is a color test whose address flag at position $n$ is the indicator of $2^n$. Replace the flag by the constant false function to define the default slot at a point $p$. The default can depend on $p$ but is the same for all positions there.

If slot $n$ differs from its default there must be an active probe at address $2^n$. Indeed, at any probe for which no active address is flagged, both color tests agree with the same geometric test using the false bit. This also accounts for the exceptional region where the color cannot be determined by a single integer. See `SlotCount.address`.

Suppose $m,n$ both differ from the default. Apply the simultaneous address estimate [compare_active](ProjectionPairs.lean) to the auxiliary system containing only the doubling multiplier. The possible scales are $1,2,4$. For two of these scales $u,v$,

$$
 |u2^m-v2^n|\le80,\qquad 2^m\le4\cdot2^n+80.
$$

In particular $m<n+7$. If $n\ge5$ then $m<n+3$. Choosing $n$ to be the earliest change puts every change inside a single interval of seven positions, and inside three when the interval starts at or beyond five. The inequality also holds when the two probes coincide. No change is required for exterior words, which have a constant slot.

A row can therefore be specified by a starting position, its main word, the default slot word and seven slot words. When there is no change, start at zero and repeat the default. Pad any missing terminal positions with the default. Write $C$ for the cardinality of this fixed data type excluding the starting position. There are at most $CN$ possible descriptions. Their decoded incidence rows cover the codebook by the soundness part of `ExactBoard.Print`. This gives the upper bound on $r$. The catalog formula gives the upper bound on $c$, since identifying columns can only decrease their count. The formula also gives injectivity of $G$ by injectivity of the pairing.

## 2. Normalized coordinates on a clipped chart

We need witnesses for the lower bound, including inputs with no infinite run solving the path problem. Three calibrated linear tests are $X-W,Y-W,W$. The richness condition on the affine three-plane allows their three values to be matched simultaneously. First match their values at zero. Apply the cutoff property to obtain a parameter $x$ with first coordinate strictly below the clipping threshold and exactly the same signs. Each of the three tests is still zero, since its positive and negative tests both fail.

Given $a,b\in\mathbb R$, use richness again at the point with coordinates $(a,b,1,0)$ in the four-dimensional projection, and call the new parameter $y$. For sufficiently small $t>0$ the point $x+t(y-x)$ remains below the clipping threshold. Affine linearity gives the three values

$$
 t(a-1),\quad t(b-1),\quad t.
$$

Consequently $W>0$, $X/W=a$ and $Y/W=b$. This proof of `SlotCount.see` works with the actual clipped chart. An unconstrained rank argument alone would leave the cutoff unchecked.

## 3. An identity matrix in every table

For an integer $n\ge1$ take the normalized pair $(n,n^2)$. Each chord inequality holds strictly after the fixed positive thin-region adjustment, since for every integer $m\ge0$,

$$
 (n-m)(n-m-1)\ge0.
$$

The point lies outside the strict exceptional region. The thin-region lemma places its color address within twice the width of $n$. The width is at most $1/100$, so the integer address equals $n$. The color test is exactly the value at $n$ of its flag.

For each $i=0,\ldots,e$ use $n=2^i$. The unshifted, untransformed bit of slot $j$ at that point equals one precisely when $j=i$. The coverage part of the atlas supplies an abstract word there, and fullness of the printout supplies a physical row. Its diagonal entry shows that the row is nonempty. All selected rows are different, and all selected columns are different. These witnesses use only local coverage of the finite atlas. They require no global path.

Finally for a surjective quotient map $f$ on labels, each old word is the preimage of a new word. Map the selected columns by $f$ and lift each selected row to its word downstairs. The same incidences hold, which proves `Incidence.IdentityBlock.descend`. This proves both lower bounds.

For a version that can be inverted even after forgetting the label names, see [recovery from the width](Recovery.md).
