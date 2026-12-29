# Which oracles can realize a finite open convex neural code?

## Exact classification

Let $p$ be any finite neural code in the convention of [Rational grids](RationalGrids.md). For a dimension $d$ define

$$\mathcal R_d(p)=\{Y\in\mathbb N^{\mathbb N}:\text{some exact realization of }p\text{ in }\mathbb R^d\text{ is enumerable relative to }Y\}.$$

One partial program with total oracle $Y$ enumerates rational open balls tagged by labels. Their unions must be the realizing open convex sets. The test includes every incidence pattern at every point. We also write $\mathcal R_*(p)=\bigcup_d\mathcal R_d(p)$.

For a set of binary sequences $U$ let

$$\mathcal C(U)=\{Y:\exists g\in U,\ g\le_TY\}.$$

Here a binary sequence is identified with its function into $\{0,1\}$. This is the upward closure used in Muchnik reducibility. We ask whether **some** member can be computed, separately for each oracle.

**Theorem.** For each fixed $d\ge3$, and also for $*$, the following families of sets of oracles coincide.

$$\boxed{\ \{\mathcal R_d(p):p\text{ a finite code}\}
=\{\mathcal C(U):U\subseteq 2^{\mathbb N}\text{ effectively }F_\sigma\}\ }$$

In the display one can replace $d$ with $*$. The inclusion from left to right holds also for $d=0,1,2$. The empty spectrum is included. Effective $F_\sigma$ means a union of a uniformly effectively closed sequence, with one program enumerating forbidden binary prefixes indexed by the piece number.

The statements [SpectrumIndex.fixed and SpectrumIndex.equality](SpectrumIndex.lean) concern equality of families. The spectrum of a particular code may depend on the dimension.

## Relation to effectively closed classes

There is a useful classical reformulation of the family equality. If $U$ is nonempty, fix any nonempty effectively closed piece $P\subseteq U$. Stephen G. Simpson's embedding lemma gives an effectively closed subset of Cantor space Muchnik equivalent to $U\cup P=U$. The empty case is itself closed. Consequently the same spectra can be described, one at a time, using effectively closed classes. This corollary uses [Simpson, An extension of the recursively enumerable Turing degrees, Lemma 3.3](https://sgslogic.net/t20/papers/extre.pdf).

The quoted embedding lemma deals with mass problems. The geometric and computational step here is obtaining a uniform effective union from the actual open convex model problem, including empty instances. The Lean statements in this note use the effective union formulation and do not invoke the external lemma. Selecting a nonempty piece in the preceding argument need not be effective.

## Two uniform transformations

A task consists of a mode and a literal list presentation of a finite code. Mode zero permits any finite dimension. Mode $d+1$ prescribes $d$. A single primitive recursive transformation of tasks gives indices for effective $F_\sigma$ sets $U$, simultaneously satisfying the three equivalences below.

| Original task | Corresponding property of $U$ |
|---|---|
| Some realization exists | $U$ is nonempty |
| An effective realization exists | $U$ has a computable member |
| A realization enumerable relative to $Y$ exists | $U$ has a member computable from $Y$ |

Conversely, the explicit [countable union compiler](CountableUnion.md) produces one code for every index. It gives exactly these equivalences in every dimension at least three, and excludes dimensions below three.

Composing the two maps gives a primitive recursive transformation of arbitrary tasks into codes. The new code has the original answers in **every** target dimension at least three and excludes lower target dimensions. On a positive instance the added geometric constraints of the compiler apply, including a fragmented atom and a nonsemianalytic crossing. See `SpectrumIndex.classification` and `SpectrumIndex.normalization`.

The first map is an existence theorem about primitive recursive index functions, proved by fixing a program for the uniform predicate and specializing its first argument. That proof alone does not supply a numeric value for the fixed program. Neither map requires finding a path or deciding whether the original code is realizable.

## The key difficulty with positive information

The [finite grid criterion](RationalGrids.md) already shows that ordinary realizability is equivalent to existence of a binary plan, for some two integer parameters $R,s$. To obtain the spectrum we must prove the equivalence relative to the **same** oracle.

For a realization $U_i$ one might try to mark every grid point $a$ satisfying $\overline B(a,4g_n)\subset U_i$. An enumeration of an open set only certifies affirmative answers. Waiting for all affirmative answers to arrive gives no immediate stopping rule. A failure to find evidence before a deadline would not certify a negative answer.

The proof uses the following two properties of the finite tests. A mask is honest if every mark is true, and full if every true mark is included.

* The forward tests pass for **any** honest mask at level $n$ and a full mask at level $n+1$.
* The witness test passes for a full mask at level zero and **any** honest mask at level $n$.

These are the two clauses of [BallNet.Adequate](BallRounds.lean). The cutoff and geometric margins depend on the original realization. They give one fixed pair $R,s$ for all rounds.

## From a relative enumeration to a computable branch

**Finite evidence.** A closed rational ball lies in a label exactly when a finite sublist of its enumerated open balls covers it. One implication is compactness. The other follows from inclusion. For fixed $d$ the finite coverage test is primitive recursive by real quantifier elimination with $d$ real coordinates. [BallEnumeration](BallEnumeration.lean) gives the equivalence in terms of positive finite evidence, including the reverse construction of a name from all certified inner balls.

**Stages.** A stage uses a finite initial part of the graph of $Y$. The predicate for a positive answer is primitive recursive on the observation and stage. At every such stage all marks are honest. For each fixed level only finitely many labels and grid sites matter, so eventually every true mark at that level is present. No monotonicity of the reported masks is necessary.

**A terminating transition.** Fix an initial stage $t_0$ full at level zero. Given $n$ and $t_n$, search for the first stage $u$ such that the forward tests pass from the current mask at $t_n$ to the next mask at $u$. This is a decidable search relative to $Y$. A full mask at level $n+1$ suffices by the first clause, so it terminates. Set $t_{n+1}=u$. The second clause guarantees the witness test at every level, without requiring it in the search. The sequence of stages and the resulting binary plan are computable from $Y$. See [BallSearch](BallSearch.lean) and [BallSchedule](BallSchedule.lean).

The proof allows finite constants $R,s,t_0$ to be chosen for the given realization. This is legitimate for the stated spectrum, where the machine witnessing reducibility can depend on the instance and the oracle. A uniform procedure that extracts these constants from the original enumeration is a different assertion.

## From a branch to a relative enumeration

For a branch satisfying the checks, the union of the level cells for each label is an open convex realizing family. The cells increase with the level. Any closed rational ball contained in their union lies inside one level by compactness and nesting. Membership in that level uses only a finite prefix of the branch. Containment is a finite real test. Thus we can enumerate the inner balls relative to the branch and recover all the open sets. The witnesses to exact incidence may lie on boundaries, and the program never has to compute those witnesses.

## A common index for all oracles

Use the piece number to encode $R,s$ and the dimension when the mode is unrestricted. Each piece consists of the paths through the corresponding [primitive recursive prefix test](BallPrefixes.lean). The program halts exactly on failed prefix tests. Both directions above give the relative equivalence. Specializing to the zero oracle gives the effective assertion, and the ordinary grid theorem gives nonemptiness. Specializing the common program to the encoded task gives a strictly increasing sequence of program numbers in the chosen coding.

The theorem is about the existence of presentations relative to an oracle. It does not identify the spaces of individual geometric drawings, assign unique drawings to paths, or assert that every particular realizing family has a canonical computable name.
