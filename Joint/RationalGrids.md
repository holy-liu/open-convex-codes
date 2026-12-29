# Finite rational certificates for exact open convex realizations

## Statement

Fix a dimension $d$, a label count $l$ and a finite list of rows $L$. We read each row as a subset of $\{0,\ldots,l-1\}$ and include the empty word. In particular, invalid entries and repetitions have no effect. The exact code is the set of membership patterns at **all** points of $\mathbb R^d$.

[BallPrefixes](BallPrefixes.lean) gives a single primitive recursive predicate $T(d,l,R,s,L,H)$ on natural numbers and finite lists. The last argument is a finite binary string. Write $[T_{R,s}]$ for the set of infinite binary sequences all of whose initial segments pass this test.

**Theorem.** The input has an exact open convex realization in dimension $d$ if and only if

$$\exists R,s\in\mathbb N,\qquad [T_{R,s}]\ne\varnothing.$$

The dimension and the row list vary in the primitive recursive test. This includes dimension zero, no labels, repeated labels and empty regions. The proof uses finite grids and squared rational distance comparisons. Its feature for computability is an asymmetry. In a genuine realization, any subset of the true marks is permitted on the left of a forward check. All true marks suffice on the right. The other check uses the full initial marks and accepts any subset of true marks at the current level.

The Lean statements are `BallNet.ordinary_branch` and `BallNet.accept_pr`. A successful plan also gives the realizing sets directly, by unions of specified open balls with a common cutoff.

## Scales and marks

For integers $R,s\geq 0$ put

$$g_n=\frac1{4(s+2)^{n+1}},\qquad
m_n=16(d+1)(s+2)^{n+1}.$$

The grid $G_n$ is the finite list of sites of denominator $m_n+1$ in [BallNets](BallNets.lean). Each coordinate is a difference of two integers from zero through $(R+1+m_n)(m_n+1)$, divided by $m_n+1$. Marks are indexed by these representations. Repetition of a geometric point causes no problem.

Every point of norm at most $R+1$ has a grid point at distance less than $g_n/4$. For $1\le T\le R+1$, a point of norm at most $T$ has a grid point of norm at most $T$ at distance less than $g_n/2$. To obtain the second bound, scale the point by $1-g_n/(4T)$ before rounding. This includes points on the sphere itself.

For a mask of marks at level $n$, put

$$C_{n,i}=B(0,R+1)\cap
\bigcup_{a\in G_n\ {\rm marked}\ i}B(a,g_n),
\qquad
D_i=\bigcup_{a\in G_0\ {\rm marked}\ i}
\overline B(a,g_0/2).$$

The core $D_i$ uses only the initial marks. All unions at a given level are finite.

## The three tests

In round $n$ check the following statements, with $g=g_n$.

1. **Midpoints.** For each label $i$ and two marked sites $a,b$ of that label at level $n$, every site $c$ at level $n+1$ with $\|c-(a+b)/2\|<2g$ must have mark $i$.
2. **Exclusions.** For every absent word $w$ and each next site $c$ with $\|c\|\le R+1$, suppose every $i\in w$ has a current mark within distance strictly less than $2g$ of $c$. Some label outside $w$ must be marked at $c$ on the next level.
3. **Witnesses.** For every required word $w$, some next site $c$ has $\|c\|\le R$, belongs to $D_i$ for each $i\in w$, and lies outside $C_{n,i}$ for each $i\notin w$.

The third test uses a next site only as a rational point. It reads the initial and current masks. [BallGrid](BallGrid.lean) defines the checks. [BallDistances](BallDistances.lean) proves primitive recursiveness of the rational comparisons, including distances between different grids. [BallChecks](BallChecks.lean) treats changing label counts, all subsets and the input list.

## Why passing every round suffices

For $x,y\in C_{n,i}$, their midpoint lies in the cutoff ball. Choose a next site close to it. The midpoints of the two points and of their marked centers are less than $g$ apart. The midpoint test thus puts the midpoint of $x,y$ in $C_{n+1,i}$. Taking $x=y$ proves nesting. Consequently $U_i=\bigcup_n C_{n,i}$ is open and midpoint convex, hence convex.

If a point realizes a forbidden word, the word is nonempty, since the empty word is always present. All its positive labels occur together at some finite level. Round the point within the cutoff ball to the next grid. The second test yields an extra mark there. Its open cell contains the original point, a contradiction.

For a required word, intersect the compact ball of radius $R$ with the prescribed closed cores and the complements of all undesired current cells. By the third test these compact sets are nonempty. They decrease with $n$, so their intersection is nonempty. Its points have exactly the required pattern. This is where exactness at the boundary enters the proof. The finite witnesses may change at every step.

## Why every realization supplies marks

For the given realizing family let

$$F_i(x)=\min(1,\operatorname{dist}(x,U_i^c)).$$

All complements are nonempty since the empty pattern occurs. Each $F_i$ is 1-Lipschitz, positive exactly on $U_i$, and quasiconcave. By finiteness choose a positive integer $R$ so that every required word has a witness of norm at most $R$ with positive margins at least $1/R$.

We use the quantitative convex covering lemma `QuantCover.Margin.forbid` from the dependency archive. It gives a common positive integer $K$ for all absent words and $\|x\|\le R+1$. If $t>0$ and $F_i(x)>t$ for all $i\in w$, some $j\notin w$ satisfies $K F_j(x)\ge t$. The earlier proof uses the simplex fixed point theorem. [BallMargins](BallMargins.lean) specializes this result to the original realizing family.

Take $s=2R+3K$. A true mark at $a$ means $\overline B(a,4g_n)\subset U_i$. Its center has margin at least $4g_n$. Conversely a margin strictly above $4g_n$ implies the mark is true.

* At the midpoint of marked centers the margin is at least $4g$. At distance less than $2g$ it exceeds $2g\ge 4g_{n+1}$.
* In the second test apply the covering bound at $c$ with $t=2g$. The extra margin is at least $2g/K>4g_{n+1}$.
* For the third test, round the original witness within the radius-$R$ ball to the next grid. The error is less than $g_{n+1}/2$. Positive margins there are still at least $6g_0$ since $8g_0\le 1/R$. The full initial marks place the point in each prescribed core. Any undesired current cell would give margin greater than $3g_n$ at the rounded point, contradicting the zero margin at the original witness.

This proves the asymmetric assertion precisely as `BallNet.adequate` in [BallRounds](BallRounds.lean).

## From grids to bits

Use the natural-number encoding of a triple consisting of the level, the label and the grid representation. Bits at other addresses have no effect. For a prefix of length $m$, test only rounds $n<m$ for which all addresses of levels $0,n,n+1$ lie below $m$. Every fixed round eventually qualifies. The result is the predicate $T$ above. In particular, failure of a round has a finite certificate, and a passing finite string alone need not have an infinite extension.
