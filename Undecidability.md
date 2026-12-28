# Open convex neural codes are undecidable from dimension three on

**Research manuscript · 28 December 2026 · Draft for independent checking**

## Abstract

We give a finite reduction from computation on the quadrant to realization by convex open sets. The reduction uses a sequence of points indexed by the positive integers. Their homogeneous coordinates are quadratic in the index even in an arbitrary ambient dimension. Two maps on the sequence implement the two grid shifts. An open set containing a limit point can additionally impose a condition on all sufficiently large indices. It follows that for every fixed $d\geq 3$, and also with no dimension bound, the class of finite codes admitting an open convex realization is neither computably enumerable nor co-computably enumerable. A two-color specialization produces a code with a bounded open convex realization in dimension three for which no open convex realization in any dimension has all its sets definable in an o-minimal expansion of the real field. In particular semialgebraic sets do not suffice.

We also determine the arithmetical level of recognition. In unrestricted dimension and every fixed dimension at least four it is $\Sigma^0_2$-complete by many-one reductions. For dimension three the completeness proof uses a finite disjunction. A single exact code can encode the task of computing a path in a choice of computable binary trees. This gives examples with no computably enumerable open realization and a $\Sigma^0_3$-completeness theorem for recognition with this additional effectiveness requirement.

## 1. Problem and result

A code on a finite label set $L$ is a family $C\subseteq 2^L$ containing the empty word. A family $(U_i)_{i\in L}$ realizes $C$ in $\mathbb R^d$ when
$$
 C=\big\{\{i\in L:p\in U_i\}:p\in\mathbb R^d\big\}.
$$
We consider **open convex** realizations, so each $U_i$ is open and convex. The input to a decision procedure is a finite list of words with a specified number of labels.

**Theorem 1.** Let $\mathcal O_d$ be the class of such inputs realizable in dimension $d$ and let $\mathcal O_*=\bigcup_{d\ge 0}\mathcal O_d$. For every $d\ge3$, neither $\mathcal O_d$ nor its complement is computably enumerable. The same holds for $\mathcal O_*$. The assertions are unchanged if bounded sets are required.

**Theorem 2.** Some code in $\mathcal O_3$ admits no open convex realization, in any finite dimension, whose sets are all definable with parameters in an o-minimal expansion of the ordered real field. Indeed, in every realization a specific label changes membership infinitely often on a rationally parametrized curve of degree at most two.

A bounded realization can always be obtained by intersecting every set with a large open ball containing one witness per word. The only new word outside the ball could be the empty word, already present. An open realization in dimension three works in any higher dimension by taking products with open intervals and, if needed, bounding it as above.

Theorem 1 answers [Chen, Frick and Shiu, Question 4.5](https://arxiv.org/pdf/1803.11516#page=12) and the decidability question discussed by [Kunin, Lienkaemper and Rosen, §§5–6](https://arxiv.org/pdf/2002.03542#page=20). [Bukh and Jeffs, Theorem 1](https://arxiv.org/pdf/2207.06290#page=2) give a decision algorithm in the plane and discuss what happens in higher dimensions. The open case therefore has a threshold at three. One dimension is elementary by ordering finitely many endpoints. We make no claim here for closed realizations in higher dimensions.

Our geometric starting point is the six-line lemma and rational calibration of [D'Ambrosio, Lemmas 2–4](https://hexagonmath.org/pdf/2612.05265v1#page=2), in a preprint on the failure of polyhedral realizability. We give details to make the dependency checkable. The ingredients used below beyond calibration are a common choice of four lifted points for all the operations, a convex interpolation construction on the parabola, and the use of two multiplicatively independent integer dilations with a separate translation operation.

### 1.1. Finite conditions on words

We specify finitely many Boolean implications required at every point and finitely many Boolean patterns required somewhere. These are **conditions on a code**. A universal condition is tested on each listed word separately. Each required pattern needs one word satisfying it. All of them are decidable tests on finite lists. There is a distinguished domain label $D$, and every other label implies $D$. Unless stated otherwise all conditions are internal to $D$. Boolean negation always means absence of a label.

For a specification on $N$ labels, enumerate all subsets of $2^{[N]}$ containing $\varnothing$ that pass the tests. This is a finite, effective list of ordinary exact codes. The specification has a realization if and only if **at least one** code on this list has one. We do not have to determine the exact word list of a hypothetical infinite computation. This finite disjunction, including the case of an empty list, preserves both computable enumerability and co-computable enumerability of the queried class. In the former case run the recognizers in parallel and accept on the first success. In the latter case recognize failure by waiting for rejection certificates for all candidates.

### 1.2. The finite input to the construction

A tiling instance consists of a finite set $S$ of symbols, a set $I\subseteq S$ of allowed symbols at the origin, and two relations $R_2,R_3\subseteq S\times S$. We may also specify a set $J\subseteq S$ of symbols that must occur at only finitely many sites. We seek a function $c:\mathbb N^2\to S$, with $\mathbb N=\{0,1,\ldots\}$, such that
$$
 c(0,0)\in I,\qquad
 (c(i,j),c(i+1,j))\in R_2,\qquad
 (c(i,j),c(i,j+1))\in R_3,\qquad
 |c^{-1}(J)|<\infty.                                      \tag{1}
$$
We always provide a spare symbol $\bot\notin I\cup J$ allowed next to itself in both directions and incompatible with every other symbol. It cannot occur in a valid seeded tiling.

**Proposition 3.** From this input one can effectively construct finite word conditions such that

1. a tiling satisfying (1) gives a bounded open convex realization of the conditions in $\mathbb R^3$,
2. an open convex realization of the conditions in any finite dimension gives a tiling satisfying (1).

The two conclusions will be proved separately. We first describe how the conditions enforce arithmetic on actual points of an arbitrary realization.

## 2. Rational coordinates from sign labels

Use homogeneous coordinates $P=(x,y,w,z)$ in $\mathbb R^4$. For finitely many nonzero rational linear forms $h$ we use pairs of labels $h^+,h^-$, disjoint within each pair. Write $[h=0]$ for absence of both labels. In the model used to prove existence we take a rational affine chart $g(P)=1$, a bounded open convex domain $D$ in that chart, and the exact positive and negative sides of $h$ inside $D$. Thus $[h=0]$ has its literal meaning there. Proportional forms use the same pair with order adjusted for the sign.

In an arbitrary realization, separate the two nonempty disjoint open convex sets of a pair by an affine function. It is strictly positive on the positive label and strictly negative on the negative label. **Vanishing of this separator implies $[h=0]$.** The reverse implication is never presumed. This distinction is important for the argument.

**Lemma 4 (calibration).** Given a finite list of forms as above and any nonempty open region specified by finitely many strict rational linear inequalities on chart functionals $g$, one can effectively enlarge the list and impose finite word conditions with the following properties.

- A rational $g$ in the allowable set can be chosen so the exact sign model satisfies the conditions inside any sufficiently large chart ball.
- For any realization by open convex sets in $\mathbb R^d$, there is a surjective linear map $F:\mathbb R^{d+1}\to\mathbb R^4$ such that every specified separator is a positive multiple of $X\mapsto h(FX)$ in homogeneous coordinates $X=(p,1)$.

**Proof.** We use the planar pencil fact recorded and justified in Appendix A. For a projective line of rational forms take six pairwise nonproportional forms on that line, adjoining more if necessary to complete a chosen triple to six. Within $D$ allow only the sign patterns obtained by evaluating those six forms on their two-dimensional quotient and require every strict chamber. The patterns are the twelve chambers, the twelve intervening rays, and the all-zero pattern. They can be computed by rational linear inequalities. The fact gives rank two for the selected separators. Any two are independent since all four strict sign combinations occur. In a dependent triple, the signs of the coefficients of its relation are determined up to simultaneous reversal. Indeed the only two missing strict triples are those signs and their negatives.

Start with the four coordinate forms $e_i^*$, the six pair sums and the coordinate total $e_1^*+\cdots+e_4^*$ (the sum of the four coordinates). Require the defining triples for each pair sum and for the total obtained from each of the three partitions into pairs. Require witnesses for all but one of the sixteen strict coordinate orthants, specified below. A nontrivial linear relation on the four homogenized coordinate separators would forbid at least two opposite orthants. Thus they are independent. The total separator is a strictly positive combination of them. Rescale the four to make it their sum. Uniqueness of coefficients in a basis of their span, applied to all three partitions, now forces every pair sum up to positive scale.

Every further rational projective point can be obtained by intersections of lines between previously constructed points. Here is an explicit procedure in an affine chart of the dual projective space. One coordinate point is the origin, the other three give directions at infinity and the pair sums with the origin give the unit points. In any coordinate plane we have the directions $(1,1)$ from a pair sum and $(1,-1)$ from the line between two unit points. Lift an axis point $(a,0)$ to $(a,1)$ and project back along the two diagonal directions to obtain $a\pm1$. Axis parallels give integer pairs. Intersect the line from $(0,0)$ to $(m,n)$ with height one to obtain $(m/n,1)$ for $n\ne0$ and project onto the first axis. Coordinate parallels assemble arbitrary rational pairs. For a nonzero planar point and a nonzero third coordinate, intersect the vertical through the planar point with the parallel to its radial line through the third axis point. The cases with zero coordinates are already available. Changing the initial chart covers all rational projective points. At each construction use two distinct incident lines, impose the two triples, and reuse points already present. This forces the intersection even in a larger ambient space. Relation signs give the desired orientation.

Choose rational $g$ in the stated open set with all four coefficients nonzero and outside the finitely many two-dimensional spans used for the pencils. In our application the allowable set is described by strict rational linear inequalities, so enumeration suffices. Each pencil axis meets $g(P)=1$, giving witnesses for every chamber. The chart meets every strict coordinate orthant except the one on which all four terms of $g(P)$ are negative. Include those fifteen existence requirements. A large ball contains finitely many necessary witnesses. Evaluating the four rescaled coordinate separators defines $F$. Independence gives surjectivity. $\square$

Hereafter we use $[h=0]$ only in antecedents of universal rules, or in the definition of finite sign patterns. We will demand some actual points with specified **separator** equations. These will be obtained by convexity using strict witnesses, never just from a word carrying two absences.

## 3. Four common lifts

For an open convex region $A\subseteq\mathbb R^d$ write
$$
 \widehat A=\{\lambda(p,1):\lambda>0,\ p\in A\}.
$$
It is an open convex cone. When nonempty, $\widehat A+\overline{\widehat A}\subseteq\widehat A$. To see this, perturb the first summand by the small discrepancy in approximating the second by a point of $\widehat A$, then use addition in the cone. Label tests on a vector with positive last coordinate mean tests on its affine normalization. Homogeneous linear equalities are unchanged by this normalization.

Write $u=(x,y,w)$ and let $\mathbf e_x,\mathbf e_y,\mathbf e_w,\mathbf e_z$ be the four coordinate vectors. Use four centers
$$
 a_0=\mathbf e_z,\qquad a_i=\mathbf e_i-\mathbf e_z\quad(i=x,y,w).
$$
We require $g_x,g_y,g_w>g_z>0$, so all centers lie on positive chart rays. Put
$$
 b=(2,100,1,0).
$$
There will be finitely many state names $A$. Each has a label $A^0$ and three further labels $A^x,A^y,A^w$. A state of the source model is an open convex cone $S_A$ in the three coordinates $u$, always containing $(2,100,1)$. In that model the labels in $D$ mean
$$
 A^0:\ u\in S_A,\qquad A^i:\ u+z\mathbf e_i\in S_A\quad(i=x,y,w).                 \tag{2}
$$
The coordinate vector in the three-dimensional space is identified with its first three components.

**Lemma 5 (common lifts).** For each $\nu\in\{0,x,y,w\}$ we can impose finite conditions valid in (2), using extra rational sign tests, that in every open convex realization give a single vector
$$
 Y_\nu\in\widehat D\ \cap\ \bigcap_A\overline{\widehat{A^\nu}},
 \qquad F Y_\nu=a_\nu.                                                       \tag{3}
$$

**Proof.** Fix $a=a_\nu$. Complete $a,b$ to a rational basis and denote the coordinates in it by $(t,s,r,q)$ respectively. Include the six sign pairs of the pencil
$$
 r,\quad s,\quad s-r,\quad s-2r,\quad s-3r,\quad s-4r,
$$
and the signs of $t,q$ in the calibration. Impose the pencil sign restrictions. For each strict chamber of this pencil require two witnesses with $t^+$, one with $q^+$ and the other with $q^-$. They exist near the positive chart point of $a$. Add, for every state $A$, the implication
$$
 t^+\ \wedge\ [q=0]\ \wedge\ [r=0]\ \wedge\ s^+
       \quad\Longrightarrow\quad A^\nu.                                    \tag{4}
$$
In the source it holds since the linear map in (2) for index $\nu$ kills $a_\nu$ and sends $b$ to $(2,100,1)$.

In any realization restrict to $D\cap t^+$ and slice it by the actual affine separator equation $q(F(p,1))=0$. Each strict chamber survives, by joining its two witnesses and retaining their common labels. Use the pencil fact of Appendix A within this relatively open convex slice. It supplies a point of concurrence and a segment approaching it on which the $r$ pair is absent and $s^+$ is present. The $q$ pair is absent there as well. Rule (4) puts **the same segment** in all $A^\nu$. At the endpoint $r=s=q=0$ as separator equations while $t>0$. Its homogenization therefore maps to a positive multiple of $a_\nu$. Rescale it to obtain $Y_\nu$. The endpoint belongs to $D$ since the concurrence lies in the indicated slice. $\square$

### 3.1. Implementing one addition

Let $i\in\{x,y,w\}$ and let $\ell$ be a rational linear form on $u$. To require a state $A$ to pass to state $B$ under $u\mapsto u+\ell(u)\mathbf e_i$, use the rules
$$
 A^0\wedge[z-\ell(u)=0]\ \Longrightarrow B^i,\qquad
 B^i\wedge[z=0]\ \Longrightarrow B^0.                                      \tag{5}
$$
In the source these hold if the indicated linear map sends $S_A$ into $S_B$. All signed forms used in the construction are included in Lemma 4.

In any realization, suppose $X\in\widehat{A^0}$ with $FX=(u,0)$ and $\ell(u)\ge0$. By (3), $X+\ell(u)Y_0$ is still in $\widehat{A^0}$ and satisfies the true first separator equation in (5). Therefore it is in $\widehat{B^i}$. Adding $\ell(u)Y_i$ keeps it there and makes $z=0$. We conclude that
$$
 X+\ell(u)V_i\in\widehat{B^0},
 \qquad V_i=Y_0+Y_i,\qquad FV_i=\mathbf e_i.                                 \tag{6}
$$
In particular $V_i\in\widehat D$. For all operations and all states we fix the same four lifts once. After any sequence of legal steps from $X$ with total coordinate change $u'-u$ the resulting vector is
$$
                     X+\sum_{i=x,y,w}(u'_i-u_i)V_i.                          \tag{7}
$$
The identity holds in the homogenized space of the given realization. Equality of the four displayed coordinates alone would not imply equality of points when $F$ has a kernel.

## 4. The finite specification

Use base states $G,E$, a state $C_a$ for every $a\in S$, and a state $P_{k,a}$ for every $k=2,3$ and $a\in S$. We frequently omit the superscript $0$ in tests at the base $[z=0]$. All operations in the following table consist of two applications of (5), with a fresh intermediate state after the first. The second update uses the current coordinates.

| Source | First update | Second update | Destination |
| --- | --- | --- | --- |
| $G$ | $y\gets y+2x+w$ | $x\gets x+w$ | $G$ |
| $C_a$ | $y\gets y+(k^2-1)y$ | $x\gets x+(k-1)x$ | $P_{k,a}$ |
| $E$ | $x\gets x+(k-1)x$ | $w\gets w+(k^2-1)w$ | $E$ |

Use the last two rows for both $k=2,3$. The last row acts as inverse dilation after division by $w$. All increments used in the deductions below are positive.

Require the following further conditions.

1. **Seed.** For each of the eight strict sign choices of $(x-w,y-w,z)$ require a word carrying that sign choice, $w^+$ and $G^0$.
2. **Exclusion.** $E^0$ implies $(y+w-2x)^+$.
3. **Tiles.** At $[z=0]$ with $G^0$ present and $E^0$ absent, require exactly one $C_a^0$. Under the same conditions require $a\in I$ if $[x-w=0]$ and $[y-w=0]$ hold. Whenever $P_{k,b}^0$ is also present require $(b,a)\in R_k$.
4. **Finite exception condition.** Use a separate open convex label $H$. Within $D$ require
$$
 [x=0]\wedge[w=0]\wedge[z=0]\ \Longrightarrow H.
$$
At the tile tests of item 3, presence of $H$ requires $a\notin J$. If $J=\varnothing$ this item can be omitted.

Use Lemmas 4 and 5 with all required forms and states. No rule involves an infinite index set. The symbols $x,y,w,z$ are formal coordinates used for naming rational sign tests. In particular the specification contains no multiplication of unknowns.

## 5. Extracting a tiling from any realization

By the seed requirement, there is $X_1\in\widehat{G^0}$ with $FX_1=(1,1,1,0)$. Indeed take one witness for each strict sign choice. The origin lies in the convex hull of their triples of actual separator values $(x-w,y-w,z)$. Otherwise separation yields a nonzero linear functional positive on all the triples, impossible for a point from the opposite orthant. The corresponding convex combination retains $G^0$ and $w^+$, so it can be rescaled to $w=1$.

For positive integers $n$ put
$$
 X_n=X_1+(n-1)V_x+(n^2-1)V_y,\qquad FX_n=(n,n^2,1,0).                          \tag{8}
$$
The first row of the table shows by induction that every $X_n$ carries $G^0$. The second row takes $X_n$ carrying $C_a^0$ to **exactly $X_{kn}$** carrying $P_{k,a}^0$, by (7). No choice of a new witness is made.

**Claim.** If $n=2^i3^j$, then $E^0$ is absent at $X_n$.

Indeed an $E^0$ vector over $\lambda(n,n^2,1,0)$, $\lambda>0$, would yield by the last row an $E^0$ vector over
$$
 \lambda(kn,n^2,k^2,0)=\lambda k^2(n/k,(n/k)^2,1,0)
$$
whenever $k$ divides $n$. Repeating would give an $E^0$ vector over a positive multiple of $(1,1,1,0)$, against the strict exclusion test. This step needs only existence over the indicated coordinates.

Use the unique symbol at $X_{2^i3^j}$ as $c(i,j)$. The seed test in item 3 gives the allowed origin and the two forward operations give exactly the two adjacency constraints. The points reached by the two orders of the operations agree by (7).

Finally $X_n/n^2\to V_y$. By (6) this limit belongs to $\widehat D$, and its coordinates under $F$ are $(0,1,0,0)$. The three zero tests put $V_y$ in $\widehat H$. Openness gives $H$ at every sufficiently large $X_n$. Unique factorization makes $(i,j)\mapsto 2^i3^j$ injective, so at most finitely many sites carry symbols in $J$. This proves the second assertion of Proposition 3.

## 6. Constructing a three-dimensional model from a tiling

Suppose $c$ satisfies (1). For $n\ge1$ define $a_n=c(i,j)$ if $n=2^i3^j$, and $a_n=\bot$ otherwise. In particular
$$
                (a_n,a_{kn})\in R_k\qquad (k=2,3).
$$
Multiplication by $2$ or $3$ keeps a number with any other prime factor in the spare class. Only finitely many $a_n$ lie in $J$.

Use $w>0$ and write $(t,v)=(x/w,y/w)$ for the two coordinates of a state after normalization. Define $f$ by linear interpolation of $n^2$ at successive nonnegative integers. It is convex since its consecutive slopes increase. On each interval with left endpoint $n$,
$$
 f(t)=t^2+(t-n)(n+1-t),\qquad f(t+1)=f(t)+2t+1.
$$
The following formulas specify open convex cones by taking the positive homogenizations of open convex subsets of the $(t,v)$ plane:
$$
 \begin{aligned}
 S_G:\quad &t>1/2,\qquad v>f(t)-1/100,\\
 S_E:\quad &t>0,\qquad v>t^2,\\
 S_{C_a}:\quad &(t,v)\in S_G,\qquad
          v>2nt-n^2+1/10\quad\text{for every }n\ge1\text{ with }a_n\ne a.
 \end{aligned}                                                               \tag{9}
$$
We use the same name for a normalized section and its cone. The last family of inequalities is locally finite for purposes of intersection, since $2nt-n^2\to-\infty$ uniformly for $t$ in a bounded interval. Hence each set is open. The seed $(1,1)$ lies inside $S_G$.

At a point of $S_G\setminus S_E$ we have $t^2-1/100<v\le t^2$ and the distance from $t$ to a unique positive integer $n$ is less than $1/50$. In fact the product of the distances to the two consecutive integers is less than $1/100$ and the larger distance is at least $1/2$. The inequality indexed by $n$ in (9) fails since
$$
 2nt-n^2+1/10=t^2-(t-n)^2+1/10>t^2.
$$
Every inequality indexed by $m\ne n$ holds since $|t-m|>49/50$. Thus exactly $C_{a_n}$ is present.

Take each intermediate state to be the image of its source cone after the first update. Take $S_{P_{k,a}}$ to be the image of $S_{C_a}$ after both updates. These maps are invertible and linear in homogeneous coordinates. The first row of the table sends $S_G$ into itself by the translation identity for $f$. The last sends $S_E$ into itself by $(t,v)\mapsto(t/k,v/k^2)$. All state cones contain $(2,100,1)$. For instance, the preimages to check for a dilated tile have normalized coordinates $(2/k,100/k^2)$ or $(2,100/k^2)$ with $k\le3$. These lie strictly above both the interpolant and all the indicated tangents plus $1/10$. For the first intermediate state the preimage is $(2,95)$, and for the last it is $(2/k,100)$.

At a tile test near integer $n$, suppose $P_{k,b}$ also holds. Then $(t/k,v/k^2)\in S_{C_b}$ and it is outside $S_E$ since $v\le t^2$. Consequently $|t/k-m|<1/50$ for some integer $m\ge1$ with $a_m=b$. The integer $|n-km|$ is less than $(1+k)/50<1$. Thus $n=km$ and the required edge is legal. This verifies the implications on the whole region, including points of the parabola and all transition boundaries.

Choose an integer $T$ larger than $(n+1)^2$ for all the finitely many $n$ with $a_n\in J$, using $T=1$ if none occur. Use the extra label $H=\{y>Tw\}\cap D$. On $x=w=z=0$ the chart requires $y>0$. At every tile test carrying a symbol from $J$ we have $v\le t^2<(n+1)^2<T$. This verifies item 4.

Now take the chart of Lemma 4 with $g_x,g_y,g_w>g_z>0$, use (2) for the states, and the exact signs inside a large bounded open chart ball $D$. The four centers and the seed normalize to points of the chart. The center witnesses of Lemma 5 occur arbitrarily near the centers. All eight strict seed patterns occur arbitrarily near the seed, since the three independent rows $x-w,y-w,z$ vanish on its ray and $g$ does not. The exclusion follows from $v>t^2\ge2t-1$. The table gives (5), including at every point satisfying a zero test. Choose the ball large enough for all finite witness requirements. Outside $D$ there are no labels. This is a bounded open convex realization in an affine three-space and completes Proposition 3. $\square$

## 7. Computability

For completeness we give the elementary seeded form of the computation-to-tiling argument. Use deterministic Turing machines on a one-sided tape, started on a blank tape, with a distinguished left end. This model has an undecidable halting problem. A finite input may be written by a finite initialization stage, and a two-sided tape can be folded into two tracks. The halting set is computably enumerable by simulation, so its complement is not computably enumerable.

Use a cell alphabet containing tape letters and a head together with its state and underlying letter. A legal configuration has one head. The next letter (possibly marked with the new head) at a cell depends on its own letter and the letters of its two neighbors, with a sentinel $\#$ on the left of cell zero. Denote the update by $\phi(l,b,r)$, defining it arbitrarily on unused local contexts. A tile records $(l,b,r)$ and a bit marking the initial row. The center and right entries cannot be $\#$. Horizontal compatibility requires overlap in the two shared entries and equal bits. Vertical compatibility requires the next center to be $\phi(l,b,r)$, the sentinel status of the left entry to be unchanged, and the next bit to be zero. Require the origin to have bit one, sentinel on the left and initial head at its center. On bit-one tiles with a nonsentinel left entry require a blank center. Append the isolated spare symbol. These finite rules force row zero to be the blank initial configuration and every subsequent row to be the unique next configuration. Conversely such a computation fills the quadrant. The spare cannot propagate from the origin since it has no edge to or from an ordinary symbol.

- To represent **nonhalting**, exclude every tile with a halting head at its center and take $J=\varnothing$. A tiling exists exactly if the machine never halts.
- To represent **halting**, allow halting heads, make a halted configuration persist, and take $J$ to consist of tiles with a nonhalting head at the center. A nonhalting run has exactly one such tile in every row. A halting run has only finitely many in total. This time a tiling meeting (1) exists exactly if the machine halts.

If open convex codes were computably enumerable, use the first construction, Proposition 3 and the finite list in §1.1 to recognize nonhalting. If their complement were computably enumerable, use the second construction and recognize nonhalting by waiting for every candidate to be certified unrealizable. Both are impossible. Since positive instances have dimension three and negative instances have no dimension, each argument applies without change in every fixed dimension at least three and with no dimension bound. This proves Theorem 1. $\square$

## 8. A code that cannot be realized by tame sets

Use symbols $0,1,\bot$, force symbol zero at the origin, let horizontal neighbors have opposite bits and vertical neighbors have the same bit, and use the isolated spare as before. Take $J=\varnothing$. There is a tiling with $c(i,j)=i\bmod 2$. Take the **exact code** of the source realization of §6 for this tiling. In every realization of this code the proof of §5 applies, including when some labels have different shapes from those in the source.

For real $t\ge1$ put
$$
 X(t)=X_1+(t-1)V_x+(t^2-1)V_y,\qquad
 p(t)=\frac{X(t)_{1:d}}{X(t)_{d+1}}.
$$
The denominator is positive on this entire ray. Membership in the label $C_0^0$ at $p(2^i)$ alternates with $i$. If that label were definable with real parameters in an o-minimal expansion of the real field, its inverse image under $p$ would be definable and hence a finite union of intervals and points. Such a set is eventually constant in membership. This contradiction proves Theorem 2. For semialgebraic sets one can instead substitute the parametrization directly into finitely many polynomial signs, each of which is eventually constant. $\square$

In particular no description by finitely many strict linear inequalities suffices, and the stronger failure already concerns one label in every realization. The source model in §6 uses a locally finite family of cuts on the normalized plane. That infinitude is compatible with the finiteness of the code.

## 9. The exact level in the arithmetical hierarchy

A subset of the natural numbers is $\Sigma^0_2$ if membership of $e$ is equivalent to $\exists a\,\forall b\,R(e,a,b)$ for a computable predicate $R$. A many-one reduction makes one computably chosen query and returns its answer. A disjunctive truth-table reduction makes a computably chosen finite list of queries and returns their disjunction. We fix any effective encodings of finite word lists and reject syntactically invalid inputs.

**Theorem 6.** Recognition of open convex codes containing the empty word is $\Sigma^0_2$-complete under computable many-one reductions with no dimension bound, and separately in every fixed dimension $d\ge4$. In dimension three it is in $\Sigma^0_2$ and is complete for that class under disjunctive truth-table reductions. In particular, already in dimension three its Turing degree is that of the second jump.

We prove an upper bound by a quantitative result on covers. Then we show how to implement a single-query reduction, at the cost of an extra dimension in the positive construction. All the reductions are in computability theory. Their finite outputs may be exceptionally large.

### 9.1. A cover estimate

For the upper bound fix $d\ge1$, put $Q=[-1,1]^d$ and use Euclidean unit vectors. We may suppose all sets $U_i$ lie in the interior of $Q$ by bounding and rescaling the realization. For a nonempty label define its concave margin on $Q$ by
$
 f_i(x)=\min_{\|u\|_2=1}\bigg(\sup_{p\in U_i}u\cdot p-u\cdot x\bigg).
$
The support function here is continuous by boundedness. The minimum exists, is positive precisely on $U_i$ by separation, and is at least $r>0$ whenever $B(x,r)\subset U_i$. The function $f_i$ is $1$-Lipschitz in Euclidean distance as an infimum of functions with that bound. In particular, $B(x,f_i(x))\subset U_i$ when the margin is positive, by the supporting inequalities in the whole space. Put $f_i=-1$ for an empty label. On $Q$ we have
$
 -2d\le f_i(x)\le 1-\|x\|_\infty.
$

Choose a witness for each word. Fix $r=1/N$, $N\ge1$, small enough for every label present at every one of these finitely many witnesses to have margin at least $r$. Thus for any simultaneously active family there is a point in $Q$ with margin at least $r$ for every member.

**Lemma 7 (quantitative cover).** Suppose $0<\rho\le1$, $B(x,\rho)\subseteq Q$ and this open ball is covered by labels in a subfamily $J$. Then
$
                 \max_{j\in J} f_j(x)\ \ge\ \frac{r\rho}{8d}.
$

*Proof.* Drop empty sets from the cover. Put $\eta=r\rho/(8d)$ and suppose every $f_j(x)<\eta$. By a minimizing support at $x$, choose an inward unit normal $n_j$ such that for every $y\in Q$
$
              f_j(y)\le f_j(x)+n_j\cdot(y-x).
$
On the closed ball of radius $\rho/2$ about $x$, normalize the numbers $\max(0,f_j(y))$ by their strictly positive sum to get continuous weights $\lambda_j(y)$. Set $V(y)=\sum_j\lambda_j(y)n_j$. For the labels of positive weight at $y$ choose their common deep witness $p$. It may depend on $y$. Then
$
 V(y)\cdot(p-x)\ge r-\eta,\qquad
 \|V(y)\|_2\ge\frac{r-\eta}{2d}>\frac{r}{4d},
$
using $\|p-x\|_2\le 2\sqrt d\le2d$. Brouwer's fixed point theorem applies to the continuous self-map $y\mapsto x-(\rho/2)V(y)/\|V(y)\|_2$ of that closed ball. At a fixed point
$
    V(y)\cdot(y-x)=-(\rho/2)\|V(y)\|_2<-\eta .
$
But each positive weight implies $f_j(y)>0$ and hence $n_j\cdot(y-x)>-\eta$. Their weighted average contradicts this last inequality. $\square$

### 9.2. A finite test at each resolution

For a forbidden nonempty word $\sigma\notin C$, the intersection of its labels is covered by the remaining labels. Write $a_+=\max(a,0)$ and take an empty maximum of nonnegative numbers to be zero. Lemma 7 applied at each point with positive minimum margin gives the closed condition
$
 \max_{j\notin\sigma}(f_j(x))_+
 \ \ge\ \frac{1}{8dN}\min_{i\in\sigma}(f_i(x))_+ .                     \tag{10}
$
If $\sigma$ is the set of all labels the right side must vanish, since otherwise that word occurs.

For fixed $d,N$, at stage $m\ge1$ use the nested grid $Q_m=Q\cap (2^{-m}\mathbb Z)^d$. The unknowns are real values of all $f_i$ at the grid points. Impose the following finite constraints.

1. Require the displayed bounds $-2d\le f_i(x)\le1-\|x\|_\infty$, the Lipschitz inequalities $|f_i(x)-f_i(y)|\le\|x-y\|_1$ and midpoint concavity whenever all three points are present.
2. Require (10) at every grid point for every forbidden nonempty word.
3. For every nonempty $w\in C$ and each $1\le k\le m$, require some $q\in Q_k$ with $f_i(q)\ge1/N-d2^{-k}$ for $i\in w$ and $f_i(q)\le d2^{-k}$ for $i\notin w$.

These are Boolean combinations of weak rational linear comparisons. Enumerating the alternatives and eliminating variables in each finite system decides feasibility. An actual realization passes every stage for some $N$, by rounding its witnesses to the grids.

Conversely, if every stage for one $N$ is feasible, take a diagonal subsequence of solutions over increasing stages. Boundedness and the closed finite constraints yield a solution on the union of the grids. For fixed $k$ the choices in condition 3 are finite, so that condition is closed as well. The Lipschitz bounds give unique continuous extensions to $Q$. Dyadic midpoint concavity implies concavity by continuity, and (10) holds everywhere by continuity. Thus $\{x\in Q:f_i(x)>0\}$ are convex and open in $\mathbb R^d$ since the boundary of $Q$ has no positive values. Every forbidden word is excluded by (10), and for each prescribed nonempty word an accumulation point of the witnesses as $k\to\infty$ has exactly its labels. The exterior gives the empty word.

This proves an upper bound $\exists N\,\forall m$ with a computable matrix for each fixed dimension. With no bound include $d$ in the existential quantifier. A dimension-zero instance is elementary and can also be handled by taking a product when the empty word is present.

## 10. A lower bound with a computable run

Fix a computable predicate $R$. At stage $s$ compute the least $a\le s$ such that all tests $R(e,a,b)$ with $b\le s$ succeed, taking $s+1$ if the search fails. This nondecreasing sequence of candidates is eventually constant exactly if $\exists a\,\forall b\,R(e,a,b)$. Indeed any true witness eventually bounds the candidates, and an eventually constant candidate passes every test.

Program a deterministic machine to run these finite stages indefinitely, spending exactly one step in a designated marking state at each change of candidate. Use the quadrant tiles of §7 with no halting restriction, and let $J$ consist of tiles with the marked head at the center. Before imposing finiteness of $J$, the seeded tiling is unique, total and uniformly computable, since every entry can be obtained by a finite simulation. Its marked sites are finite exactly for the intended positive inputs. Proposition 3 and the disjunction of §1.1 give the disjunctive truth-table lower bound in three dimensions.

For a many-one reduction we must produce **one exact list** without knowing whether the marks stop. We will compute only positive intersections of the source labels. The next lemma explains why this is enough.

### 10.1. Two extra labels

Let $L$ be the original label set and let $W\subseteq 2^L$ be the words satisfying all universal requirements, including the empty word. Suppose the existence requirements are positive, each asking that all labels in some $\tau\subseteq L$ occur together. This holds in our construction, since a prescribed strictly negative sign means presence of a separate negative label. Let $\Delta\subseteq 2^L$ be a downward closed family containing every $\tau$ and the empty set.

**Lemma 8 (encoding a specification by one code).** Adjoin two labels $P,N$. Form the exact code
$
 \mathcal B(W,\Delta)=
 W\ \cup\ \{\sigma\cup\{P\}:\sigma\subseteq L\}\
   \cup\ \{\sigma\cup\{N\}:\sigma\in\Delta\}.                             \tag{11}
$

- Every open convex realization yields a realization of the specification on a separating hyperplane.
- If a bounded open convex realization in dimension $d\ge1$ of the specification has nerve $\Delta$, then (11) has a bounded open convex realization in dimension $d+1$.

Here the nerve consists of precisely the label sets occurring simultaneously, possibly with other labels.

*Proof.* Both new labels occur and never together. Strictly separate their open convex regions by an affine hyperplane, in the sense that they lie in the two opposite open half-spaces. On the hyperplane all words lie in $W$. For each $\tau$, words $\tau\cup\{P\}$ and $\tau\cup\{N\}$ occur. Their joining segment crosses the hyperplane while retaining $\tau$. This proves the first part.

For the converse use concave continuous margins $f_i$ for the original realization on all of $\mathbb R^d$, as above, using $-1$ for empty regions. In coordinates $(p,t)$ take
$
 K=\{(p,t):\epsilon\|p\|^2+(t-1)^2<(1+\delta)^2\}.
$
Initially label $i$ means $f_i(p)+Mt>0$ in $K$, and $P,N$ mean $t>0,t<0$ there. Nothing occurs outside $K$. On $t=0$ the words are in $W$. For $t<0$ the original active labels form a face of $\Delta$, and for $t>0$ any subset is allowed with $P$.

Choose $M>0$ large enough for all original labels to be strict near $(0,2)$, even if originally empty. For every face $\sigma\in\Delta$ select a point $p_\sigma$ of simultaneous membership. Take $\delta>0$ small so those memberships stay strict over $p_\sigma$ throughout $[-\delta,0]$, and the upper pole is still in the full-label neighborhood. Finally take $\epsilon>0$ sufficiently small that the lower boundary over each $p_\sigma$ has negative height. This boundary point has all required original inequalities strict. The lower and upper patches have infinitely many exposed points since $d\ge1$.

Assign distinct exposed points on the lower patches to all faces of $\Delta$, and two separate lists of points on the full upper patch to all subsets of $L$ and to the words in $W$. A supporting plane moved a little inwards cuts off an arbitrarily small cap by strict convexity and compactness of the closed ellipsoid. Choose the closed caps pairwise disjoint and inside the prescribed strict neighborhoods on their respective sides of $t=0$. At a cap assigned to $\sigma$, intersect **each original label outside $\sigma$** with the open half-space retaining the rest of the ellipsoid. Throughout that cap, including the cutting plane inside $K$, the original word is now exactly $\sigma$.

Each lower cap gives $\sigma\cup\{N\}$ and the first upper list gives all $\sigma\cup\{P\}$. For the second upper list, cut a strictly smaller cap from $P$ alone, with its closure inside the first cap away from the first cutting plane. This exposes exactly $\sigma\in W$ wherever $P$ was removed. No other word is created, including on the two cutting planes. All regions are open convex and bounded. $\square$

## 11. Computing the nerve without a last marking time

For the computation of §10, $a_n$ in §6 is computable on **every** input, including negative ones, by simulating only the required part of the run. The following minor variant of the source will allow us to compute the nerve for sufficiently large thresholds. It does not change the finite specification or the extraction from arbitrary realizations.

Use a sufficiently large rational open box in the chart $g(P)=1$, for instance $|P_i|<B$ for all four coordinates, with the prescribed finite witnesses inside. The sign and center witnesses can be chosen rationally before simulating the machine. Keep all definitions of §§3–6 with these two changes.

1. Use $t>0$ and $v>2nt-n^2$ for **every integer $n\ge0$** in $S_E$ instead of $v>t^2$. This open convex region is locally a finite intersection, implies $v>2t-1$ and is invariant under $(t,v)\mapsto(t/k,v/k^2)$ by using the test at $kn$ for the target test at $n$. On $S_G$ absence of $S_E$ still implies $v\le t^2$. The uniqueness proof in §6 only uses membership in $S_G$ and this weak inequality. It also applies to the preimage of an incoming color at such a point since $v/k^2\le(t/k)^2$. All required common interior points remain valid.
2. Use $H=D\cap\{w<1/T\}$ in the chart, for a positive integer $T$. This contains the required axis. At a tile test with index $n$ we have $w>0$, $z=0$, $|t-n|<1/50$ and $v\le t^2$. Consequently $1/w=g_x t+g_y v+g_w$ is bounded above by a computable function of $n$. For any finite set of marked indices a sufficiently large $T$ keeps $H$ off their tile tests.

Thus for a positive input every sufficiently large $T$ works. For a negative input the regions and their nerve are still well-defined. The only condition we might fail is the prohibition of marks under $H$. All positive witnesses still occur.

### 11.1. Finite character for the strict systems

Consider any intersection omitting $H$, including the domain when needed. Homogenize the box by $g>0$ and $|P_i|<B g(P)$. We get finitely many homogeneous strict linear inequalities and finitely many blocks. Each block is the pullback under a linear map to $(X,Y,W)$ of one of the following systems. Every block has $W>0$. The inequalities indexed by $n$ have integer index.

| Type | Additional requirements |
|---|---|
| $G$ | $X>W/2$ and $Y>(2n+1)X-(n(n+1)+1/100)W$ for $n\ge0$ |
| $C_a$ | The $G$ block and $Y>2nX-(n^2-1/10)W$ for $n\ge1$ with $a_n\ne a$ |
| $E$ | $X>0$ and $Y>2nX-n^2W$ for $n\ge0$ |

The first envelope is exactly the piecewise-linear interpolant minus $1/100$ after division by $W$. Intermediate states and shifted copies require only composition with linear maps. The systems are homogeneous in the original coordinates before chart normalization.

**Lemma 9.** In any finite-dimensional real vector space, a system of this form has a strict solution if every finite subsystem has one.

*Proof.* Induct on the dimension, with the empty system immediate. A nonempty strict homogeneous system is finitely infeasible in dimension zero. In positive dimension normalize solutions of increasing finite truncations to unit length. Take a convergent subsequence, with nonzero limit $R$. It satisfies every weak comparison.

We construct a residual system for a perturbation $R+\lambda Q$ with $\lambda>0$ small. Keep each single strict linear row that is tight at $R$. In a block with $W(R)>0$ only finitely many rows matter near $R$, by the negative quadratic leading term on the right and local boundedness of $X/W,Y/W$. Keep just those tight at $R$. For a block with $W(R)=0$, the weak inequalities force $X(R)=0$ and $Y(R)\ge0$ by the unbounded positive slopes. There are two cases.

- When $Y(R)=0$, the entire block vanishes at $R$. Keep it on $Q$.
- When $Y(R)>0$, keep only the requirements $W>0$ and $X>W/2$ or $X>0$ as appropriate. For any such $Q$ the ratio $X/W$ of $R+\lambda Q$ is fixed, while $Y/W$ tends to positive infinity as $\lambda\downarrow0$. All other rows in the block then hold simultaneously.

Every retained linear row vanishes on $R$ and each retained block kills $R$ in all three coordinates. The retained conditions thus descend to the quotient by the span of $R$. Every finite subfamily is feasible there by projecting a solution of the original finite subfamily. Induction provides a simultaneous solution, which we lift to $Q$. The preceding cases, finitely many blocks and finitely many individual rows give a common sufficiently small $\lambda>0$. This proves the lemma. $\square$

It follows that strict feasibility is decidable. Search for an infeasible finite truncation by rational linear elimination. In parallel search rational vectors for a solution. At a rational vector, each normalized ratio is known and the downward quadratic tails are eventually automatic with an effective cutoff. For instance for $0\le X/W\le m$, the chord and tangent rows after $2m+3$ are negative and decrease without bound, so one can continue to a negative value below $Y/W$ for both envelopes. Only finitely many colors need be queried. The full strict system is open by the same local finiteness, hence any solution gives a rational one. Lemma 9 proves termination of this two-sided search.

### 11.2. Queries involving the threshold label

For a proposed intersection containing $H$, let $A$ be the strict region for the other requirements inside $D$. If $A$ is empty the answer is negative. Otherwise $A\cap\{w<1/T\}$ is nonempty for all sufficiently large $T$ exactly when
$
                     \overline A\cap\{w\le0\}\ne\varnothing.                 \tag{12}
$
This uses compactness of the closed chart box. Its converse follows by taking points of $A$ arbitrarily close to a witness for (12).

The closure of nonempty $A$ is obtained by weakening all its inequalities in the chart. Indeed, the segment from a weak point towards any strict point, with the weak endpoint removed, satisfies every strict row. Decide (12) by testing the weak rows, $g(P)=1$ and $w\le0$. Infeasibility is witnessed by a finite truncation by compactness. For feasibility, enumerate an integer $m\ge1$ and choose independently in each block either
$
 W=X=0,\quad Y\ge0,\qquad\text{or}\qquad W>0,\quad 0\le X\le mW .
$
In the second case retain the weak rows through $2m+3$. All later right sides are negative and below the lower bound from the zeroth row. This finite rational linear test is sufficient. Conversely a weak solution has some finite common $m$ for the positive denominators and satisfies the zero branch in every other block. Thus both searches together terminate.

We obtain a computable family $\Delta$ of the simultaneous label sets that persist for large $T$. Each membership question is monotone in $T$ and the label set is finite, so a **single** sufficiently large $T$ has exactly this nerve. The family contains all positive requirements on every input. No bound on the time of the last mark has been used.

### 11.3. Conclusion of the reduction

Compute the finite universal word family $W$ just by its Boolean tests, and compute $\Delta$ as above. Output the single explicit family (11). If the input satisfies $\exists a\,\forall b\,R(e,a,b)$, choose $T$ large enough for the nerve to stabilize and for the finitely many marks. Lemma 8 gives a realization in four dimensions. Conversely any realization of (11) in any finite dimension gives a realization of the specification, hence by §5 a valid tiling with finitely many marks. Determinism forces the given run, so the input is positive. Together with §9 and the three-dimensional list reduction of §10 this proves Theorem 6. $\square$

The exact-code conversion also implies that the minimum embedding dimension of the positive outputs of this reduction is four. Indeed, the separating slice of a three-dimensional realization would realize the specification in at most two dimensions, contrary to the surjectivity in Lemma 4. This observation makes no claim about excluding a different reduction directly into dimension three.

## 12. Computing realizations

We use a weak notion of effective presentation. An oracle $Z$ presents an open set if a program with access to $Z$ enumerates rational open boxes whose union is the set. For finitely many labels we ask for all these enumerations. No negative membership test is supplied. The ordinary computable case uses no oracle. Throughout, computability statements about existence of a realization or path relative to $Z$ are nonuniform. In particular the program may depend on the realization.

A binary tree is a prefix-closed subset of the finite binary strings. A path is an infinite binary sequence whose every finite prefix is in the tree. We first give a stronger coding theorem.

**Theorem 10.** From a uniformly computable sequence $(T_a)_{a\ge0}$ of binary trees one can effectively produce one finite code $C$ with the following properties.

1. It is open convex if and only if at least one tree has an infinite path. Whenever it is realizable its minimum dimension is four.
2. For every oracle $Z$, the following are equivalent.

   - $Z$ computes a path in some $T_a$.
   - $C$ has a $Z$-presented open convex realization in dimension four.
   - $C$ has a $Z$-presented open convex realization in some finite dimension.

Thus a single code can encode a choice among countably many closed path problems. The proof requires the exact output code to be independent of all the choices.

### 12.1. The nerve uses only a finite prefix

In §11 the only nonconstant part of a color block is the decision at each $n$ to include the additional raised tangent. Allow an arbitrary binary sequence of these decisions independently for each different pullback map. Even if many colors occur, two blocks at the same map can be merged by taking the union of their extra rows. There is a **fixed finite list** of possible maps independent of the tiling alphabet. Indeed they are the base and three shifted projections in (2), composed when needed with inverses of the finitely many updates or their two-step compositions. The sign tests, chart and sufficiently large box for the prescribed witnesses can also be fixed independently of the alphabet. Only the names of state copies and the Boolean tile rules change.

For any conjunction selected from this finite list, the nerve procedure of §11 halts for every assignment of the binary sequences. No consistency or computability assumption about them entered the termination proof. Each run reads just finitely many bits. Compactness of the finite product of binary sequence spaces gives a uniform finite bound on the indices read. This bound is effective. Explore the computation branching at unread bits, storing answers already given, and run the branches in rounds. If the computation tree had infinitely many nodes, finite branching would give an infinite path consistent with some assignment, contrary to termination. Running the finitely many conjunctions this way gives a computable bound $K$. It covers the limiting nerve tests involving $H$ as well.

It follows that with any alphabet, the first $K$ symbols $a_1,\ldots,a_K$ determine the entire eventual nerve. For a given subfamily one can form the merged bit sequences on that prefix and use arbitrary continuations. No assertion of finite dependence is being made about the exact words of the original realization.

### 12.2. Encoding the choice of a tree

Modify the initialization in §7. Give each cell a read-only track that remains unchanged under the vertical update. In the initial row require a fixed padding of length $K+5$ starting at the origin, then a unary string of length $a$, a delimiter, and an arbitrary infinite binary sequence. These are finite nearest-neighbor tests, with position tags on the padding and separate symbols for the unary part, delimiter and bits. The local rules alone also allow an endless unary part. Mark exactly the initial-row tiles with unary centers, so the finite-occurrence test forces a delimiter. The remaining tape starts blank apart from the initial head. Let the deterministic machine read $a$ and check successively all finite prefixes of the supplied bits, including the empty prefix, for membership in $T_a$. It enters a forbidden halting state on the first failure. The given uniform decision algorithm ensures each check finishes.

Before the delimiter every random choice is outside the domain of dependence of the first $K$ symbols of the integer sequence. Indeed, a tile at $(i,j)$ depends at initialization on cells no farther right than $i+j+1$, by radius one and the recorded triple. If $2^i3^j\le K$ this is less than the padding length. The other positive integers use the fixed spare. This common prefix can therefore be computed by finite simulation without a tree choice. It determines the eventual nerve $\Delta$ of any valid run by §12.1. Even if there is no run, use the same prefix and an arbitrary extension in the nerve computation. All the positive witnesses of the specification are insensitive to the color sequence. The resulting $\Delta$ is a downward closed family containing them. Output (11) with the universal requirements of this instance.

Every geometric realization recovers a valid run by Lemma 8 and Proposition 3, and any path gives a source with finitely many marks and hence a four-dimensional realization. The dimension assertion follows as in §11.3.

### 12.3. From a path to an open presentation

A $Z$-computable path and the fixed integer $a$ give all the symbols by finite simulation relative to $Z$. Take a sufficiently large integer $T$ for the marks and the stabilized nerve. Its existence suffices, since it may be part of the finite program.

Each source label is the strict positive set of a $Z$-computable continuous concave function on chart coordinates. For a linear comparison take its signed slack. Keep the separate slack $W$ in each block and divide each indexed slack by $(n+1)^2$. Missing optional rows can be replaced with $W$. The resulting functions converge effectively to $W$ uniformly on every bounded box, by the displayed coefficients of §11.1. Their infimum including the limit and the remaining finite constraints is computable on such boxes by truncation, concave and positive exactly on the region. All normalized slopes are effectively bounded.

Use these functions in place of the margins in Lemma 8. They have precisely the positivity and concavity required there. The parameters $M,\delta,\epsilon$ can be chosen rational, and the finitely many cap cuts can have rational coefficients. To see the latter, first use the strict disjointness and neighborhood conditions for the closed caps, with positive room between the nested cuts, and then perturb their planes slightly. Compactness and the strict inequalities at interior points of the caps preserve all conditions. These finitely many choices may again be included in the program. The final strict positive sets are $Z$-presented by enumerating small rational boxes with verified positive margins, using the local Lipschitz bounds and rational inequalities.

### 12.4. From an open presentation to a path

Three elementary facts about finite-dimensional computability will be useful.

- A nonempty closed convex subset of a known compact rational box, with complement relatively enumerable open in $Z$, has a $Z$-computable point. Its projection onto a coordinate is a compact interval. Exclusions of closed rational subintervals can be enumerated by finding finite covers of the corresponding compact slabs by the enumerated complement. If the projection is a singleton, find arbitrarily short rational neighborhoods covering it in this manner. Otherwise choose a rational point of its interior, nonuniformly. Intersect with the chosen computable coordinate slice and repeat. The complement remains enumerable on each slice by computable substitution. No uniform decision of whether the interval is a singleton is needed.
- Two disjoint nonempty $Z$-presented open convex regions admit a separating affine form with $Z$-computable coefficients. Impose the weak sign inequalities on all rational points enumerated inside the two opens, and a margin of one on two fixed rational interior points, one on each side. These are closed linear conditions with relatively enumerable open violations. An appropriate finite coefficient box exists by ordinary separation and scaling. Apply the first fact. Density gives weak signs everywhere on the opens, and nonconstancy makes the signs strict by openness.
- A consistent finite linear system of equations with $Z$-computable real coefficients has a dense set of $Z$-computable points in its solution space. Fix a nonsingular pivot minor of the actual rank and take rational free coordinates. The finite choice of minor may be nonuniform. Restricting enumerable open sets by computable affine maps preserves their presentations, by enumerating rational boxes mapped inside generating boxes.

First separate $P,N$ and parametrize their separating slice computably in $Z$. This gives a $Z$-presentation of a model of the specification. Choose separating forms as above for its finitely many sign pairs. Linear rescaling in Lemma 4 gives a $Z$-computable $F$. In detail, the coefficients of the total in the independent coordinate basis can be obtained by solving a finite system, and they normalize the coordinate forms. The seed equations have a solution in the required open cone, so a $Z$-computable one can be chosen by the third fact.

There is a small issue about closure points in Lemma 5. We never need an algorithm for the closure of an enumerated open set. In the affine $q=0$ slice take three $Z$-computable witnesses in the relatively open chambers numbered $0,4,8$ with $t^+$ present. Their existence follows from the two strict bracketing witnesses for each chamber. The proof in Appendix A applies to this very triangle. In its plane the intersection of the two independent separators for $r,s$ is the desired common point. It is obtained by solving two linear equations. Positive normalization now gives a $Z$-computable $Y_\nu$. Do this for all four lifts.

Equation (8) thus gives a $Z$-computable sequence of actual points after affine normalization. At each grid site exactly one of finitely many color labels contains the point. Test membership by waiting for a rational box containing it strictly, in parallel for all colors. The successful test computes the tile. Reading the initial row therefore yields the delimiter and the infinite binary path, computably in $Z$. This proves Theorem 10. $\square$

## 13. Two consequences for effective presentations

**Theorem 11.** The oracles that suffice to present every open convex code are exactly those computing a path through every infinite computable binary tree. These are called oracles of PA degree. In fact there is a *single* code of minimum dimension three requiring this power in any dimension. There is also an effective construction of such a code of minimum dimension four. In particular there are open convex codes with **no** computably enumerable open realization in any finite dimension.

*Proof of sufficiency.* For a given realizable code fix $d,N$ as in §9.2. The possible solutions of its grid tests can be organized as a computable binary tree. Enumerate all scalar variables on the dyadic grids once, and encode each value in $[-2d,1]$ by nested closed bisections. Use a fixed computable schedule giving every variable infinitely many bisections. A string of length $m$ is a node if its finitely many dyadic interval constraints together with the stage $m$ test are feasible. Variables currently outside the grid simply have their original bounds and the indicated interval constraints. Tests are nested, so this is a tree. A full solution gives an infinite path. Every infinite path determines a full solution since the intervals shrink to points and each finite-stage feasible set is closed and bounded in its variables.

A path computes all grid values uniformly and the known Lipschitz bound computes the continuous extensions. Their positive sets inside the cube have enumerable open presentations relative to the path. This argument also preserves the particular possible dimension.

*Proof of necessity.* Enumerate programs $\Phi_i$. The tree $D_0$ of strings $s$ with $s(i)\ne\Phi_i(i)$ whenever $i<|s|$ and the computation finishes in at most $|s|$ steps is infinite and computable. Its paths are binary diagonally noncomputable functions. Such a function computes a path through any infinite computable binary tree. Given a prefix with infinitely many extensions, form the index of a program ignoring its input and searching both children for a level with no extension. It outputs the first child bit found to be dead. The diagonally chosen bit at this index must give an infinite child, also when both children are infinite. Conversely the tree property supplies a path through $D_0$. No computable binary function is such a path, by its own index.

Use Theorem 10 with every $T_a=D_0$. This gives the assertion in dimension four. For dimension three take the exact code of one of the unaugmented source models of §12.2 for any path and any fixed $a$, with a sufficiently large threshold. Its code is finite. Every realization of that code satisfies the specification, so the extraction in §12.4 applies directly, omitting the first separation of $P,N$. Necessity follows in any dimension. Lemma 4 forces dimension at least three. The sufficiency argument applies to that very code. This last existence argument does not claim an effective procedure to list the words of the chosen three-dimensional model. $\square$

The path characterization of PA degrees is classical. We included the diagonal argument to specify exactly the oracle requirement. For terminology see [*Low upper bounds of ideals*, §2](https://math.berkeley.edu/~slaman/papers/low_bounds.pdf#page=4).

**Theorem 12.** Recognition of codes with a computably enumerable open convex realization is $\Sigma^0_3$-complete under computable many-one reductions in any finite dimension without a specified bound, and separately for every fixed $d\ge4$. Hardness holds even for inputs promised to have ordinary open convex realizations of minimum dimension four.

Here $\Sigma^0_3$ denotes predicates of the form $\exists a\,\forall b\,\exists c\,R(e,a,b,c)$ with a computable matrix.

*Upper bound.* Existentially select programs enumerating rational open boxes for the labels and, as necessary, the dimension. Ignore syntactically invalid enumerator outputs. There are three tests.

1. For any two enumerated boxes for one label and any closed rational subboxes strictly inside them, require their convex hull eventually to be covered by finitely many boxes for that label. This is equivalent to convexity, by compactness in one direction and by choosing subboxes around two given points in the other.
2. For each forbidden nonempty word, require every closed rational box strictly inside one enumerated box for each active label eventually to be covered by boxes of the other labels. This excludes the word exactly. A counterexample point has an entire small closed box about it in the active labels, and a compact box covered by the others has a finite subcover.
3. For each prescribed word choose a nonempty compact rational box strictly inside one enumerated box for each active label, together with the finite stages showing this. Require that at no stage is this compact box covered by the inactive labels. The active conditions are vacuous for the empty word. By compactness there is a witness point, which need not be rational.

All finite cover checks reduce to rational linear tests. In the first test the hull of the two boxes is the convex hull of finitely many rational vertices. Its points are described using nonnegative coefficients summing to one. To find an uncovered point choose one failed strict inequality in each covering box and solve the resulting weak system. The third test adds only finitely many initial existential choices and universal checks. The remaining form is $\forall b\,\exists c$ after the initial choices, proving the upper bound.

*Lower bound.* For a computable $R$, use a computable tree on the symbols $0,1,\#$ with finite blocks separated by $\#$. Each binary block, completed or unfinished, must be a node of $D_0$ from Theorem 11. The length of the first completed block is $a$. A separator ending the next block, numbered $b=0$, or any subsequent block numbered $b$, is allowed only when some $c$ at most that block's length satisfies $R(e,a,b,c)$. These requirements give a computable prefix-closed tree. Encode it in binary using fixed two-bit codes, retaining an incomplete bit only if it can be completed to a legal next symbol.

There is always a path, by taking an unending first block in $D_0$. A computable path must have infinitely many separators, since a last infinite block would be a computable path through $D_0$. It therefore supplies an $a$ with $\forall b\,\exists c\,R(e,a,b,c)$. Conversely, given such an $a$, first use any node of $D_0$ of length $a$. Find the witnesses $c$ in order by search, selecting a node of $D_0$ of length $c$ each time by finite search. This constructs a computable path.

Apply Theorem 10 to the constant sequence repeating this binary tree. Every output has minimum ordinary dimension four. It has a computably enumerable open convex realization exactly on positive inputs. Products with open intervals preserve effective presentations in higher dimensions. This proves Theorem 12. $\square$

## Appendix A. Verifying the pencil fact

We use the result of [D'Ambrosio, Lemmas 2–3](https://hexagonmath.org/pdf/2612.05265v1#page=2). Here is a proof with an extremal argument on the cyclic list of ray endpoints.

For six distinct lines through zero in the source plane, take the list of their joint signs. On the circle there are twelve successive chambers separated by twelve rays. On a ray exactly one sign is absent. At zero all signs are absent. In an open convex domain in any finite dimension, let the twelve sign labels be open and convex and impose that list, witnessing every chamber. Then the six affine separators span a space of dimension two. In some affine plane they concur at an interior point of the domain, and each of the twelve ray words occurs on a segment of its separator approaching this point.

**Reduction to a plane.** Choose witnesses for chambers $0,4,8$ in cyclic order. On a side of their triangle the endpoints retain two fixed signs. On the source circle these signs allow just the five consecutive chambers and the four rays between them. Each of the four other pairs has a nonempty closed interval of absence on the side, since the two opposite open signs occupy disjoint end intervals. The four absence intervals are disjoint because two zeros force all zeros. Passing through the side thus traverses all five chambers. The three sides witness every chamber. The vertices cannot be collinear, since on a line two affine signs cannot display four strict combinations.

**Ray endpoints in this plane.** On the separator of the pair missing at a given source ray, take a point carrying that ray word. It exists by joining the neighboring chamber witnesses, keeping their five common signs. Do this also for the opposite ray. The segment between these two points crosses each other separator in a unique interior point. On the segment the two ray words occupy relatively open end intervals by convexity, leaving a nonempty closed interval $I$ of all-zero words containing every crossing. Record the two endpoints of $I$, one per ray, in a cyclic list of twelve records. The six planar lines are pairwise nonparallel.

Choose a linear functional separating all *distinct* recorded points in value. Mark the records of greatest value. We claim at least four different lines have marked records. If at most three lines did, every marked record would correspond to a nontrivial interval $I$. Indeed a singleton interval contains all five crossings, forcing all six lines through its point. At a maximum this would give marked endpoints on every line. And on a nontrivial interval only one endpoint can maximize. Hence there would be at most three marked records.

Take a maximal consecutive block of marked records. The two unmarked neighbors bounding this block have circular distance at most four steps through the block. Along those at most five ray positions, at most five of the six indices vanish or flip. Consequently all these rays share a common strict sign. Fix a marked position inside the block, with separator $L$. The two bounding ray words have opposite signs for the index of $L$. Take points of these two words on their own separators sufficiently close to their respective recorded endpoints that both have value strictly below the maximum. Their joining segment retains the common sign and crosses $L$. Its crossing value is below the maximum. On $L$ this places the crossing in the direction from the marked endpoint into its nontrivial interval $I$. The marked endpoint is in the closure of the common open sign region. The segment from that endpoint towards the crossing, excluding the endpoint, therefore carries the common sign by convexity and openness. This contradicts the initial portion belonging to $I$.

Applying the claim to both the functional and its negative, the maximum and minimum points each lie on at least four lines. They share at least two lines and hence coincide. All records therefore coincide. This proves concurrence and the required ray assertions.

**Rank in the full domain.** The first two separators have independent restrictions in the directions of this plane. Translate the three chamber witnesses by a common sufficiently small vector parallel to their simultaneous zero flat. Openness preserves the three words. The same planar argument puts the translated crossing on every separator. Consequently each of the six affine forms vanishes on a relatively open part of the common zero flat of the first two. It vanishes on the whole flat and is their linear combination. $\square$

## Sources and verification scope

- A. Chen, F. Frick and A. Shiu. [Neural codes, decidability, and a new local obstruction to convexity](https://arxiv.org/abs/1803.11516), Question 4.5. The earlier undecidability result there concerns good covers.
- A. Kunin, C. Lienkaemper and Z. Rosen. [Oriented matroids and combinatorial neural codes](https://arxiv.org/abs/2002.03542), especially §§5–6.
- B. Bukh and R. A. Jeffs. [Planar convex codes are decidable](https://arxiv.org/abs/2207.06290), SIAM J. Discrete Math. 37 (2023), 951–963.
- I. D'Ambrosio. [A convex neural code with no open polyhedral realization in any dimension](https://hexagonmath.org/2612.05265v1), Hexagon 2612.05265v1, 21 December 2026, [archived version](https://doi.org/10.5281/zenodo.25471659). We use its pencil, calibration and projection ideas. This recent preprint discloses substantial AI assistance. The number refers to Hexagon.
- The connection to [LeftToSolve, neural-code-convexity-decidable](https://lefttosolve.com/p/neural-code-convexity-decidable) is the any-dimension conclusion of Theorem 1 for codes containing the empty word.

This is an AI-generated research draft for verification. No external peer review, proof of priority or acceptance by a proof platform is asserted. The mathematical argument uses ordinary proofs throughout. Computational or formal checks accompanying this manuscript have the more limited scopes specified in their own documentation.
