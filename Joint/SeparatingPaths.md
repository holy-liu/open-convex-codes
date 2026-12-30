# Separating Baire paths from an oracle spectrum

## Result and scope

Fix a finite open convex code together with a dimension requirement, and call the resulting task $x$. Assume that $x$ has no effective realization. Write $S(x)$ for the oracles relative to which it has a realization. For any primitive recursive test $P(d,u)$ on finite sequences of natural numbers there is a uniform effective $G_\delta$ class $H_{x,d}$ in Baire space such that

$$
H_{x,d}\ne\varnothing
\quad\Longleftrightarrow\quad
\exists f\in\mathbb N^{\mathbb N}\ \forall n\ P(d,f{\upharpoonright}n).
$$

Every member of $H_{x,d}$ is noncomputable and lies outside $S(x)$. The same primitive recursive matrix works for all tasks, including those with no ordinary realization. The hypothesis on $x$ is needed for the conclusions about that matrix. The test on the empty prefix is included.

The general version takes a primitive recursive relation $R$ for which no computable oracle satisfies

$$
\exists e\ \forall n\ \exists u,m\ [u\preceq Y\ \land\ R(x,e,n,u,m)].
$$

For the geometric application, use the [uniform arithmetic description](ComparingSpectra.md) of the oracle spectrum. A computable oracle permitting a realization would give a realization relative to the zero oracle by transitivity, hence an effective one. The relevant Lean statements are `OracleBarrier.task_excludes`, `FiniteOracle.uniform`, `SplittingMap.matrix_pr` and `SplittingMap.separation`.

The output here is a class of sequences of natural numbers. To prove a matching lower bound for comparison of **finite codes**, one must still pass to a suitable binary class and construct the finite comparison instance with the required spectrum.

## A finite obstruction for each program

Fix a proposed program $e$ and a starting prefix $a$. There exist an extension $v$ of $a$ and a request $n$ for which no oracle continuing $v$ can supply a valid answer. In [OracleBarrier](OracleBarrier.lean) the finite evidence for an answer consists of $u,m$ and a string $w$ of length greater than $n$ extending both $u$ and $v$, with $R(x,e,n,u,m)$. Allowing a common extension matters because an answer may use fewer oracle values than the starting prefix.

Suppose instead that such evidence is available at every extension for every request. Starting with $a$, search for evidence at request $0$ and replace the prefix by $w$. Repeat at requests $1,2,\ldots$. Each search terminates under the supposition. The nested words after request $n$ have length greater than $n$, so the resulting oracle is computable. All the answers are witnessed on its prefixes. This contradicts the hypothesis on $R$.

## A map given by stabilizing approximations

[BarrierLimit](BarrierLimit.lean) considers candidate pairs $(v,n)$ in numerical order. At stage $s$ inspect codes up to $s$ and search for refutations with evidence codes below $s$. The least genuine obstruction always survives once considered. Each of the finitely many smaller candidates eventually fails. Thus the bounded computation stabilizes on the least genuine obstruction for each fixed input.

Starting from the empty word, [SplittingMap](SplittingMap.lean) assigns a word $M(u)$ to every source node $u$. For the child $u^\frown i$ at level $e=|u|$, proceed in three steps.

1. Append $i$ to $M(u)$. This distinguishes the children.
2. At the next address $j$, append $1$ if program $e$ on input $j$ returns zero, and $0$ otherwise. The bounded evaluation converges to this digit.
3. Extend the resulting word to the chosen obstruction for program $e$.

Induction on $u$ proves pointwise stabilization of the primitive recursive approximations $M_s(u)$. Along each source branch the words strictly increase in length. Their union avoids the target by step 3 and disagrees with every total computable function somewhere by step 2. Each source digit can be recovered from the corresponding address in the limit map. This uniqueness argument does not require the limit map to be computable.

## Removing the limit map from the membership test

[LimitBranches](LimitBranches.lean) asks for two implications for every node $u$ and digit $i$.

$$
\begin{aligned}
M(u)\preceq Y &\implies P(d,u),\\
M(u)^\frown i\preceq Y &\implies M(u^\frown i)\preceq Y.
\end{aligned}
$$

The empty node starts the reconstruction. Reading the next digit and applying the second implication repeatedly gives a source branch. The first implication checks every node along it. Conversely, the union along a passing source branch satisfies both implications because the distinct children split at the next digit.

For each triple $(u,i,b)$ require a stage $s\ge b$ and a prefix of $Y$ long enough to evaluate both implications with $M_s$ in place of $M$. These are primitive recursive checks on finite data. If the limit implications hold, a sufficiently late stage works for every lower bound $b$. If either fails, choose $b$ after both approximations have stabilized. No later check can succeed for that triple. This gives the effective $G_\delta$ test without a modulus of convergence.

## Context

Related work on Muchnik degrees and effective classes includes [Joshua A. Cole's dissertation, Proposition 107 and Theorem 112](https://www3.nd.edu/~cholak/papers/cole.pdf#page=97) and [Stephen G. Simpson's embedding lemma, Lemma 3.3](https://sgslogic.net/t20/papers/extre.pdf). The present formalization proves the separation statement above directly. It makes no priority claim.
