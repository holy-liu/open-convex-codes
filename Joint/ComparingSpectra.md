# Comparing the oracle spectra of two finite codes

The [matching lower bounds and fixed-target classification](SpectrumCompleteness.md) use the upper bounds proved here.

The [planar comparison theorem](Planar.md) gives primitive recursive decisions for two planar inputs and treats comparisons where just one input is planar.

## A uniform upper bound

For a task $p$ let $S(p)$ be the set of total oracles $Y:\mathbb N\to\mathbb N$ relative to which its open convex realization can be enumerated by rational balls. The task specifies a finite code and either a fixed dimension or permission to use any finite dimension. Comparing tasks allows two different dimension requirements.

The predicates

$$S(p)\subseteq S(q)\qquad\text{and}\qquad S(p)=S(q)$$

are **lightface $\Pi^1_1$**, uniformly in both inputs. This includes dimensions below three. The same upper bounds hold with the second input fixed. The proof produces a primitive recursive tree test on finite sequences of natural numbers for the existence of an oracle that separates the two spectra. This is an upper bound in the analytical hierarchy. It gives no finite decision procedure for the comparison.

* [OracleComparison](OracleComparison.lean) proves the two bounds and the fixed-target versions.
* [BaireTree](BaireTree.lean) gives the tree convention, its recursive equivalent and the closure arguments.
* [OracleTests](OracleTests.lean) and [FiniteOracle](FiniteOracle.lean) establish the uniform arithmetic test used in the proof.

## One program for every length

By the [rational grid construction](RealizationSpectra.md), a realization relative to $Y$ exists exactly when $Y$ computes a binary branch passing a primitive recursive family of tests for some choice of finite parameters. Write $P(p,k,h)$ for the grid test on a finite bit list $h$ with parameters $k$.

Consider a program $c$ that can report a bit value $b$ at position $i$ using a finite initial part of $Y$. For an available prefix $u$, say that it reports $(i,b)$ if it returns zero within the bounded evaluation at stage $|u|$ on the encoding of $(i,b,u{\upharpoonright}j)$ for some $j\le |u|$. This condition is primitive recursive and persists upon extending $u$.

A faithful reporter means that some finite prefix supports the bit actually taken at each position, and no finite prefix supports its opposite. Such a reporter exists exactly when the bit sequence is computable in $Y$. In one direction enumerate the reports using the graph of the oracle. In the other direction use the positive finite graph observations from the oracle computation. Each finite list of values supplies such an observation and the observations along the true oracle eventually suffice for every positive output.

A candidate program need not be faithful a priori. Pair $k$ with $c$ into one number $e$. At length $n$, ask for $u$ of length at least $n$ and an encoded bit list $h$ of length $n$ passing $P(p,k,h)$. For each $i<n$ require a report of $h_i$ on $u$ and **no** report of the other bit on that same finite observation. Call this primitive recursive test $R(p,e,n,u,m)$, with $m$ the number coding $h$.

Suppose the test succeeds on some true prefix of $Y$ at every length. Every position receives a report. Two incompatible reports on two true prefixes would both persist at every sufficiently long true prefix. Taking $n$ above the position and both lengths contradicts the negative check. Thus there is one well-defined output sequence and all its prefixes pass. Conversely a faithful reporter for a branch succeeds for each $n$ by taking a sufficiently long prefix for the finitely many needed reports. This proves

$$Y\in S(p)\iff\exists e\,\forall n\,\exists u,m\,
   [u\preceq Y\ \land\ R(p,e,n,u,m)].$$

Here the negative check is bounded even for a program that diverges or contradicts itself. The parameter $e$ is chosen before quantifying over lengths.

## A single sequence for noninclusion

Store the following information in a function $f$ on the naturals.

| Address | Value |
|---|---|
| $0$ | A successful index $e$ for $p$ |
| $4i+1$ | Oracle value $Y(i)$ |
| $4i+2$ | Encoding of a successful pair $(u_i,m_i)$ at length $i$ for $p$ |
| $4i+3$ | A length $d_i$ refuting index $i$ for $q$ |

For every triple $(i,u,m)$ require both of the following.

1. If the decoded pair at $4i+2$ is $(u,m)$, then $u\preceq Y$ and $R(p,e,i,u,m)$.
2. The conjunction $u\preceq Y$ and $R(q,i,d_i,u,m)$ fails.

The first guard lets us use the length of the *queried* list to bound the addresses needed. All the data for this triple are visible in the first $4i+4|u|+4$ entries. At length $N$ inspect the triples with numerical encodings below $N$ for which this bound is at most $N$. Every triple is eventually inspected. Thus a passing branch exists exactly when there is an oracle in $S(p)\setminus S(q)$. The same argument works for any two families given in the arithmetic form above.

Intersecting each test with its earlier tests gives a prefix-closed tree with the same paths. Replacing a recursive test by a bounded simulation that rejects on any detected earlier failure preserves the paths as well. The tree is generally infinitely branching. Its well-foundedness is the stated coanalytic condition. For equality, take the conjunction of the two inclusions by using the first entry of a potential counterexample branch to choose its direction.
