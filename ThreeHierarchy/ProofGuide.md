# Open convex neural codes in three dimensions

**Undecidability and completeness at the second arithmetical level under disjunctive truth-table reductions**

Research note accompanying the Lean 4 development. 28 December 2026. Prepared for holy-liu with substantial assistance from OpenAI Codex. The proof is offered for independent review. No assertion of priority or journal acceptance is made.

## 1. Result and interpretation

For a finite label set $I$, a family of open convex sets $U_i$ in $\mathbb R^d$ produces the code

$$
\mathcal C(U)=\{\{i\in I:x\in U_i\}: x\in\mathbb R^d\}.
$$

All codes under consideration contain the empty word. Repeated labels and out-of-range indices in an input word have no effect. The recognition problem $O_d$ asks whether the input equals $\mathcal C(U)$ for some such family. The predicate $O_*$ permits an arbitrary finite dimension.

**Theorem.** For each fixed $d\ge3$, both $O_d$ and its complement fail to be computably enumerable. The same statements hold for $O_*$. Each of these recognition predicates $O_d$ and $O_*$ is $\Sigma^0_2$-complete under disjunctive truth-table reductions.

In detail, membership has the form $\exists u\,\forall v\,T(x,u,v)$ with a computable matrix. In the opposite direction, let $P(e)$ have that form on the natural numbers. A primitive recursive map produces a finite list $L_e$ of exact codes. If $P(e)$ holds, some member is realizable in dimension three. If $P(e)$ fails, no member has a realization in any finite dimension. The list is fixed before any query is answered. Its length need not be one.

The question of decidability was raised by [Chen, Frick and Shiu](https://arxiv.org/abs/1803.11516) and studied further by [Kunin, Lienkaemper and Rosen](https://arxiv.org/abs/2002.03542). [Bukh and Jeffs](https://arxiv.org/abs/2207.06290) proved decidability in the plane. Together these results locate the transition between two and three dimensions. The planar theorem is cited here and is outside the Lean development.

The easiest way to audit the scope is to read [Statements.lean](Statements.lean). It specifies the open sets, exact words, quantifiers and reduction independently of the internal abbreviations. See especially `uniform_upper`, `uniform_lower`, `three` and `unrestricted`.

## 2. The three-dimensional section

The starting point is the [earlier formalization](https://github.com/holy-liu/open-convex-codes/blob/main/SingleProof.lean) of unrestricted undecidability. The pencil and calibration ideas build on [D’Ambrosio](https://hexagonmath.org/2612.05265v1). The six-line arguments are proved inside the development.

An auxiliary source space has six coordinates $((x,y,w,z),u,v)$. A finite family $S$ of linear tests includes sign pairs. Positive and negative labels are separate open sets. In an arbitrary realization, the vanishing of an actual separator implies absence of both labels. The converse is unnecessary.

The three-dimensional construction changes the required witnesses. At a point of a realization all tested signs and carrier data must admit a joint source explanation. In the other direction two types of witnesses suffice.

1. For any three tests, every simultaneous triple of source values must occur in some source explanation of a witnessed sign and carrier pattern. Two values suffice for the pencil argument. Three suffice to compare the coefficients that normalize addition.
2. Put $g(x,y,w,z)=2(x+y+w)+z$. Every pattern of active signs and carrier membership at $((p,0),0)$ with $g(p)>0$ must be contained in a witnessed pattern. Containment suffices because these are open conditions.

Both are predicates on a finite set of words once the finite machine is chosen. They are independent of the variable input. The proof uses finite truth tables nonconstructively. It does not require an algorithm that synthesizes them uniformly from a machine description.

**Section lemma.** There is a single three-dimensional affine parametrization that supplies these witnesses simultaneously. Begin with the chart $g=1$ and the two auxiliary coordinates zero. Only finitely many active patterns at the chart need representatives. By openness their inclusions persist for all sufficiently small perturbations of the three direction vectors. Fix the offset and choose directions $u_1,u_2,u_3$ inside the resulting product of neighborhoods. First choose $u_1$ off the kernels of all nonzero forms in $S$. For each possible nonzero pivot $h$, add to the next list the residuals

$$
k-\frac{k(u_1)}{h(u_1)}h.
$$

Retain the original forms to cover a zero pivot. Repeat for the other two directions. Each choice avoids only finitely many proper hyperplanes. Back substitution matches any three prescribed measurements that come from a common point, including dependent triples. This argument concerns triples of measurements and does not require arbitrary six-dimensional sign patterns to survive.

A final truncation by one open half-space retains a representative of every realized sign and carrier pattern and creates the empty word outside. All labels pull back to open convex sets. See `Slice.generic`, `Slice.stable`, `Slice.region` and `draw` in [Three.lean](Three.lean).

## 3. Lower bound and the tail condition

The calibration recovers the four projective coordinates and common lifts of four centers. The lifts give displacement vectors $V_x,V_y$ shared by all state transitions. Starting from a seed, the points in the homogenized realization are

$$
X_m=X_1+(m-1)V_x+(m^2-1)V_y,\qquad m\ge1.
$$

Their recovered coordinates are $(m,m^2,1,0)$. Multiplication by each selected prime acts on the same sequence. Two paths to one index agree in the full ambient space, including directions invisible to the recovered coordinates. On reachable indices reverse transport excludes the exceptional region. The remaining color is unique and the stipulated local rules hold.

For a computably enumerable predicate $p(e,a)$, write

$$
B(e,b)\quad\Longleftrightarrow\quad \forall a\le b\;p(e,a).
$$

This is computably enumerable by a bounded parallel search. Every $\Sigma^0_2$ predicate can be written $P(e)\iff\exists a\,\neg p(e,a)$. Hence $P(e)$ holds exactly when $B(e,b)$ holds for only finitely many $b$. The primitive-recursion construction forces each true instance of $B$ in every admissible copy, and marks exactly those instances in a reference copy.

Two distinct primes $p_0,p_1$ index the row $m=p_0^e p_1^b$. One propagated bit is required at $p_0^e$ and survives multiplication by $p_1$. The reference copy sets this bit precisely on the row. This prevents unrelated prime factors from creating infinitely many copies of a single exceptional event. See `Row.forward` and `Row.backward` in [Hierarchy.lean](Hierarchy.lean).

For a reference run with no marked row sites at indices $m\ge N$, introduce an open half-space

$$
2y+z>2(N+1)^2 w.
$$

It contains positive rays through both centers $(0,0,0,1)$ and $(0,1,0,-1)$. At clean carrier points with $z=0$, membership forces the nearby integer index to be at least $N$. The value of $N$ is an existential source parameter, absent from the input code. In the reverse direction the strengthened focus argument forces the two lifted centers into the extra open cone. Their sum is $V_y$. Since $X_m/m^2\to V_y$, all sufficiently large indices belong to the cone. The propagated bit therefore rules out infinitely many positive instances of $B(e,b)$.

The resulting finite tests on words allow enumeration of all valid exact codes at a given width. The enumeration and filtering are primitive recursive. This final step is the source of the finite disjunction.

## 4. A closed condition for absent words

Let $U_i$ be a realization. The empty word makes each complement nonempty. Work with the truncated distance

$$
F_i(x)=\min(1,\operatorname{dist}(x,U_i^c)).
$$

It is 1-Lipschitz and positive exactly on $U_i$. Its positive superlevel sets are convex. Indeed, a ball of common radius about each endpoint can be transported to any convex combination by translating both endpoints by the same small vector.

Choose a natural number $R$ so all word witnesses may be taken in the closed ball about zero of radius $R$. There is an integer $M>0$ such that at a chosen witness each present label has value at least $1/M$. Each absent label has value zero.

**Uniform cover estimate.** There is one integer $K>0$ that works for every subfamily $J$, every $x$ with $\|x\|\le R+1$ and every $0<\rho\le1$. If the closed ball of radius $\rho$ about $x$ is covered by $U_j$ for $j\in J$, one of these sets contains the closed ball of radius $\rho/K$ about $x$.

Here is the argument implemented in [Cover.lean](Cover.lean). Every simultaneously active collection has a common witness $z$ with a closed ball of uniform radius $r>0$ inside all active sets. Finiteness of the label set permits a common radius. The witnesses can be chosen with $\|z-x\|\le D$ for a uniform $D>0$. Take $\delta=\rho/K$ so that

$$
\delta\le r/2,\qquad \delta < \rho\left(\frac{r}{2D}\right)^2.
$$

Suppose no member of the cover contains the small ball. For each $i\in J$, separate its open set from a missing point in the small ball. Obtain a normal $v_i$ of norm at most one such that membership of $y$ implies $\|v_i\|=1$ and $\langle v_i,y-x\rangle>-\delta$. Empty sets can use the zero vector.

For weights $w$ in the probability simplex on $J$, set $V=\sum w_i v_i$ and $y=x-\rho V$. The point $y$ belongs to the covered ball. Normalize the distances from $y$ to the respective complements to obtain a continuous self-map of the simplex. At a fixed point every positive weight corresponds to an active set at $y$. For each positive weight, the witness point $z-rv_i$ lies in that set. Consequently

$$
\langle V,z-x\rangle\ge r/2,\qquad
\|V\|\ge r/(2D),\qquad
-\delta\le\langle V,y-x\rangle=-\rho\|V\|^2.
$$

This contradicts the choice of $\delta$. The fixed-point argument uses the simplex of labels, with no need to normalize $V$ or construct a continuous field of separating normals.

If a nonempty word $w$ is forbidden, every point in all its sets belongs to some other label. Applying the estimate yields, for $\|x\|\le R+1$,

$$
\forall t>0,\quad
  (\forall i\in w,\ t<F_i(x))\quad\Longrightarrow\quad
  \exists j\notin w,\ t\le K F_j(x).
$$

Conversely, given functions with these conditions, the sets $\{x:\|x\|<R+1,\ F_i(x)>0\}$ are open convex. The chosen witnesses give all prescribed words. At a point realizing a forbidden word, take $t$ strictly below all its positive values. The last implication forces an extra label, a contradiction. This proves the characterization used in the next step.

## 5. Finite tests with an effective matrix

Fix $d,R,M,K$ with $M,K>0$. At stage $n$ put $q=n+1$ and $\epsilon=(d+1)/q$. The grid has coordinates $j/q$ for $|j|\le (R+n)q$. Values and interpolation weights belong to $\{0,1/q,\ldots,1\}$. All constraints below are finite.

- At two grid points require $|v_i(x)-v_i(y)|\le\|x-y\|+2\epsilon$.
- For any three grid points and an allowed weight $a$, require

$$
\min(v_i(x),v_i(y))\le v_i(z)+\|z-(ax+(1-a)y)\|+2\epsilon.
$$

- For each required word choose a grid witness of norm at most $R$. Require $v_i+2\epsilon\ge 1/M$ inside the word and $v_i\le2\epsilon$ outside.
- At points of norm at most $R+1$, test the forbidden-word implication for positive grid thresholds $t$. Its premise uses $t+\epsilon<v_i$ and its conclusion uses $t\le K(v_j+\epsilon)$.

Rounding coordinates toward zero never increases the norm. Rounding values down and applying the Lipschitz bound proves necessity at every stage.

For sufficiency choose a table at every stage and one ultrafilter refining the cofinite filter on the natural numbers. At each real point take the limit of the values at its snapped grid points along this same filter. Compactness of $[0,1]$ supplies all these limits. The distance tests yield the Lipschitz bound. The three-point tests, with the weight snapped as well, yield convex superlevel sets. The witnesses have limits in the compact ball of radius $R$. The distance tests compare their varying positions to the snapped positions of their limits. For a forbidden word the strict hypotheses persist eventually, and finiteness of the label set passes the implication to the limit. Thus no common choice of nested tables is needed.

[Tables.lean](Tables.lean) proves both directions. [Complete.lean](Complete.lean) proves the computability of the matrix. It encodes signed coordinates by differences of natural numbers. Distinct encodings of a common point must agree in value, an extra test that is necessary because the Lipschitz inequalities have slack. The distance comparison $s\le\sqrt{u}$ for $u\ge0$ uses $s\le0$ or $s^2\le u$. Cross multiplication with positive denominators reduces the remaining arithmetic to natural numbers. The enumeration bounds, lookup operations and finite quantifiers are primitive recursive.

The formal result is uniform in $d$ and in the input length. Pair $R,M-1,K-1$ into one natural number. An additional existential choice of $d$ handles the unrestricted problem. This proves membership at the second arithmetical level under the original exact-word input convention.

## 6. Verification scope

The files prove the stated disjunctive classification. A reduction to a **single** exact code would be stronger. Neither such a reduction nor the separate claims concerning computable presentations in the earlier manuscript are established here. The old submitted proof and the current package have different scopes.

The simplex theorem comes from [Math_XMUM's formalization](https://github.com/math-xmum/Brouwer/tree/0733484a2d5abc562d22dadd403e8a9006730448) and its [companion paper](https://arxiv.org/abs/2607.05987). The adapted source and its MIT notice are included. The proof of the cover estimate and the geometric and computational reductions are separate files. Kernel replay and the printed axiom reports establish the formal claims relative to the indicated Lean and Mathlib versions. Historical priority and broader mathematical impact need independent assessment.

