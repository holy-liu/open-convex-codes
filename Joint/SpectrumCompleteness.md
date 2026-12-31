# Comparing realization spectra of finite open convex neural codes

Research draft · 31 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Main theorems](SpectrumCompleteness.lean) · [Exact boundary](SpectrumBoundary.lean) · [One recoverable family](SpectrumUniversal.lean) · [Verification](README.md#full-verification)

## Abstract

Which oracles suffice to describe an exact realization of a finite code? Comparing the resulting sets of oracles by inclusion or equality is lightface $\Pi^1_1$-complete. The two dimension requirements can be chosen independently from $3,4,\ldots$ and the unrestricted mode. Fixing the right task gives an exact dichotomy. Either comparison remains complete precisely when the right spectrum is nonempty and proper. A single primitive recursive family witnesses both lower bounds. Its inputs can be recovered from the incidence structure of its outputs. The proof adapts the Muchnik degree argument of Cole and Simpson, using binary diagonal avoidance to handle a path that fails to name a natural number.

## 1. The comparison problems

A code is a finite table of subsets of a finite label set. The empty word is implicit. In an exact realization by open convex sets in $\mathbb R^d$, the set of labels present at each point is a word of the code, and every word occurs. For a total oracle $Y\in\mathbb N^{\mathbb N}$, a realization relative to $Y$ has a single program enumerating rational open balls tagged by labels. The unions for each label must give the realizing sets. Different oracles may use different programs and different realizations.

Write $S_s(C)$ for the set of such oracles in mode $s$, and $S(q)$ for the same set when $q$ includes the code and mode. The mode $*$ allows any finite dimension, so $S_*(C)=\bigcup_d S_d(C)$. Lean encodes $*$ by zero and dimension $d$ by $d+1$. Call $*$ and each dimension at least three **high modes**. Every spectrum is upward closed under Turing reducibility.

**Theorem 1.** For each pair of high modes $s,t$, both of the following sets of pairs of finite codes are lightface $\Pi^1_1$-complete.

$$
\{(C,D)\mid S_s(C)\subseteq S_t(D)\},
\qquad
\{(C,D)\mid S_s(C)=S_t(D)\}.
$$

Completeness also holds when both modes are part of the input. In the latter problem the input can specify lower dimensions too. The upper bound holds for all modes.

**Theorem 2.** Fix a high left mode $s$ and any right task $q$. Each of the two sets of codes defined by $S_s(C)\subseteq S(q)$ and $S_s(C)=S(q)$ is lightface $\Pi^1_1$-complete if and only if

$$
\varnothing\ne S(q)\ne\mathbb N^{\mathbb N}.
$$

This is equivalent to ordinary realizability of $q$ together with absence of a computably enumerable realization in its specified mode. Both theorems hold under computable many-one reductions and under primitive recursive injective reductions. The fixed side for inclusion is the **right** side.

**Theorem 3.** There is one primitive recursive encoder $F(q,\langle e,i\rangle)$ and one primitive recursive decoder. For every lightface $\Pi^1_1$ predicate $B$ on natural numbers there is a program parameter $e$ working for all nonempty proper targets $q$, all $i$ and all high modes $s$. Put $C=F(q,\langle e,i\rangle)$. Then

$$
S(q)\subseteq S_s(C),\qquad
B(i)\iff S_s(C)\subseteq S(q)\iff S_s(C)=S(q).
$$

For these targets the output is normalized, admits an ordinary realization exactly in dimensions at least three and has no computably enumerable realization in any dimension. It also satisfies the [geometric conclusions of the compiler](Generation.md). For all inputs, the decoder recovers the target presentation and the paired number even after identifying repeated incidence columns and relabeling. Membership in the family up to this equivalence is primitive recursive.

The decoder reads the presentation of the output. It cannot in general recover the input from the spectrum alone. For example, different positive instances for one target all give that same spectrum.

## 2. Background and the direction of inclusion

For a mass problem $A$, write $U(A)=\{Y\mid\exists f\in A\ (f\le_T Y)\}$. Muchnik reducibility satisfies $A\le_w B$ exactly when $U(B)\subseteq U(A)$. The reversal matters here.

Joshua A. Cole and Stephen G. Simpson proved completeness for equality with, and the upper cone of, any fixed nonzero weak degree of a nonempty effectively closed Cantor class. Their proof separates Baire paths from a fixed problem and then forms a union. See [Mass Problems and Hyperarithmeticity, Lemma 5.1](https://sgslogic.net/t20/papers/masshyp.pdf#page=10) and [Theorem 5.7](https://sgslogic.net/t20/papers/masshyp.pdf#page=12). The embedding step is related to [Stephen G. Simpson, An extension of the recursively enumerable Turing degrees, Lemma 3.3](https://sgslogic.net/t20/papers/extre.pdf#page=7).

For a single fixed nonempty target, the [spectrum classification](RealizationSpectra.md), Simpson's embedding lemma and the effective compilation of closed classes already explain the ordinary many-one lower bound from Theorem 5.7. A nonempty effective union of closed pieces contains a nonempty closed piece. One can choose such a piece for a fixed target and use it in the embedding lemma. The uniform construction below avoids making that choice for varying targets. It uses the actual finite grid tests of the target and provides a recoverable reduction. No theorem from either external paper is assumed as a Lean axiom.

## 3. Membership and separation

We use the [recursive tree formulation](BaireTree.lean) of lightface $\Pi^1_1$. A predicate $B$ belongs to the class if some primitive recursive finite test $P$ satisfies

$$
 B(i)\iff \neg\exists f\in\mathbb N^{\mathbb N}\ \forall n\ P(i,f{\upharpoonright}n).
$$

All prefixes include the empty prefix. Taking the conjunction of all earlier tests gives a prefix-closed tree with the same paths. The file also proves equivalence with the computable-test version. This is the pointclass convention used throughout the formalization.

The [finite oracle test](ComparingSpectra.md) for $q$ has the form

$$
Y\in S(q)\iff \exists a\,\forall n\,\exists u,m\
  (u\preceq Y\ \land\ R(q,a,n,u,m))
$$

with $R$ primitive recursive. Failure of inclusion is witnessed by one Baire sequence encoding a separating oracle, one successful left program with evidence for each demand, and a failing demand for each right program. Any purported answer to a failing demand is checked against the oracle as its prefix becomes visible. This gives the upper bound for inclusion. Equality is the conjunction of the two inclusions. See [OracleComparison](OracleComparison.lean).

Suppose now that $q$ has no computable model. The [separation construction](SeparatingPaths.md) yields a uniform effective $G_\delta$ class $H_{q,i}$ of noncomputable oracles outside $S(q)$, with

$$H_{q,i}\ne\varnothing\iff \neg B(i).$$

Here is why the target can be an arbitrary finite task. Fix a candidate program and a starting word. Some extension must block one demand on all its continuations. Otherwise successive finite searches could answer every demand while extending the word to unbounded length. Their union would be a computable oracle in the target. The first obstruction in a fixed search order has a computable approximation that stabilizes. At level $a$ of the source tree, append the next source digit, diagonalize against program $a$ as a putative computable sequence, then extend to the obstruction for target program $a$. The limit labels split at the encoded source digits. Membership in the image requires the label implications at arbitrarily late stages, which suffices by pointwise stabilization. [LimitBranches](LimitBranches.lean) proves both directions, including recovery of a passing source path.

## 4. From a Baire problem to a binary class

Write $\mathcal D$ for the oracles computing a binary diagonally nonrecursive function. Such a function $b$ has $b(i)\in\{0,1\}$ and $b(i)\ne\varphi_i(i)$ whenever the diagonal computation halts. Given a uniform effective $G_\delta$ class $H$, we construct a binary class $K$ by a primitive recursive prefix test, with

$$
U(K)=\mathcal D\cup U(H).
$$

**Recording finite witnesses.** Write membership in $H$ as $\forall j\ \exists \ell,r\ W(j,f{\upharpoonright}\ell,r)$, suppressing parameters. Alongside each digit $f(j)$ store a pair $(\ell,r)$ witnessing demand $j$. Check a recorded demand as soon as its position and the required prefix are available. On an infinite path each demand is eventually checked. Conversely, from any $f\in H$ search for the first satisfactory pair at each position. Each search halts and needs only $f$. This gives a primitive recursive Baire test $P$ accepting the empty word whose paths have upward closure $U(H)$. See [WitnessColumns.uniform](WitnessColumns.lean).

**The two rows of a column.** Reserve addresses $\langle n,\langle k,0\rangle\rangle$ for markers and $\langle n,\langle i,1\rangle\rangle$ for padding. A transition in column $n$ at height $k$ means the marker is one and either $k=0$ or the preceding marker is zero. Impose two rules.

1. A zero marker at height $k$ requires padding bit $i$ in that column to disagree with $\varphi_i(i)$ whenever the computation has halted by stage $k$.
2. If a finite word $u$ of natural numbers has a transition at height $u(n)$ in each column $n<|u|$, require $P(u)$.

On a finite binary prefix check only triples and words coded below the prefix length, and only violations visible there. Each violation of the infinite rules has finite data and becomes visible eventually. This proves effectivity without any uniform bound on the heights.

**Decoding.** If every column has a one, searching for a transition in each column computes a Baire path from the binary sequence. Every initial segment of the resulting path is tested by rule 2. Several transitions in a column cause no ambiguity in the proof, since rule 2 tests all displayed words. If one column has no one, its padding is binary diagonally nonrecursive by rule 1. The column number can be a fixed constant for this computation. This is precisely where computing *some* solution matters. The argument does not supply a uniform procedure to decide which case holds.

**Encoding.** Given a Baire path $g$, put ones in column $n$ exactly at heights $k\ge g(n)$. For padding bit $i$ put one if the diagonal computation has returned zero by stage $g(n)$ and zero otherwise. Monotonicity of bounded evaluation proves rule 1, and the unique transition in each column gives rule 2. Alternatively, given a binary diagonally nonrecursive function, use zero markers everywhere and copy the function into each padding row. Only the empty word is then tested by rule 2. This proves the displayed identity. See [BinaryEnvelope.compactify and BinaryEnvelope.envelope](BinaryEnvelope.lean).

## 5. One finite output and the proper-target reduction

Fix an ordinarily realizable $q$ without a computable realization. In particular $\mathcal D\subseteq S(q)$ by the [oracle threshold theorem](RealizationSpectra.md). The inclusion is essential. It absorbs the extra oracles introduced by binary coding.

Form a countable union of binary classes. Component zero is $K$ for $H_{q,i}$. Component $k+1$ is grid component $k$ of $q$. The [union compiler](CountableUnion.md) with [distinct output columns](DistinctUnion.lean) turns this single indexed family into one finite code $C_i$. For every high mode $s$ the verified oracle identity is

$$
S_s(C_i)= S(q)\cup\mathcal D\cup U(H_{q,i})
        = S(q)\cup U(H_{q,i}).
$$

If $B(i)$ holds, the added class is empty and there is equality. Otherwise take any $f\in H_{q,i}$. As an oracle, $f$ computes itself, so $f\in S_s(C_i)$, whereas separation gives $f\notin S(q)$. This witnesses strict enlargement. We only need one separating oracle. Higher oracles computing $f$ may well lie in $S(q)$.

The zero oracle cannot compute any member of $H_{q,i}$ and does not belong to $S(q)$. Thus both answers occur among ordinarily realizable outputs with no effective realization. The compiler excludes dimensions below three, and the grid components give ordinary realizability in every higher dimension. The [uniform comparison theorem](SpectrumReduction.lean) includes these promises.

The [fixed-target and pair theorems](SpectrumCompleteness.lean) now follow. In particular, a single code has spectrum $\mathcal D$ in every high mode. This spectrum contains a diagonal-avoiding oracle and excludes every computable oracle. Fixing that code on the right and varying the left proves both pair lower bounds. Adding fixed mode tags gives the lower bounds for variable tasks.

## 6. Why the two exceptional targets fail

An empty target makes either comparison equivalent to failure of ordinary realization on the left. A full target makes inclusion automatic and equality equivalent to effective realization on the left.

For completeness we give the argument excluding many-one hardness in these cases. Ordinary realizability is coanalytic because it says that the spectrum includes $\mathcal D$. Failure of effective realizability is coanalytic because a successful program for the zero oracle, together with a sequence of its finite answers, is a Baire witness for success. Hence in each exceptional case the **complement** of the comparison predicate is coanalytic.

A universal bounded test $V$ on program indices $i$ checks the program at index $i$ on data with input $i$. It rejects when a bounded run reports rejection of a prefix. The [safe simulation](BaireTree.lean) represents every computable finite test at the level of paths. If the complement of $\operatorname{Well}(V,i)$ were coanalytic, take a program for its witnessing tree and specialize at that program's own index. The assertion that this tree has no path would be equivalent to its negation. Coanalytic predicates are closed under computable preimages, so the complement of a many-one complete predicate cannot be coanalytic. This proves the boundary under both reduction conventions. See [SpectrumBoundary](SpectrumBoundary.lean).

## 7. A common encoder and decoder

For [universal_comparison](SpectrumUniversal.lean) the two coordinates of the paired number specify a tree program and its argument separately. The same bounded simulation now runs program $e$ on input $i$. The program witnessing a given predicate works for every target.

The index of the joined problem is strictly increasing as a function of the numerical encoding of the entire input. The number of distinct incidence columns is strictly increasing in that index. Consequently a bounded search using this count recovers the numerical input from any equivalent output. Decode it to obtain the right task and the paired number. To recognize the family up to incidence equivalence, decode, re-encode and test equivalence. This also handles unrelated tables, for which the decoder alone has no specified answer.

## 8. Formal scope and reproduction

| Mathematical assertion | Lean declaration |
|---|---|
| Tree normal form, computable-test equivalence | `BaireTree.Coanalytic`, `BaireTree.recursive_iff` |
| Primitive recursive one-one and computable many-one conventions | `BaireTree.Complete`, `BaireTree.MComplete`, `BaireTree.Complete.many_one` |
| Two free inputs | `SpectrumOrder.fixed_dimensions`, `unrestricted`, `complete_pair`, `complete_tasks` |
| Joint reduction for inclusion and equality | `SpectrumOrder.reduce_fixed`, `uniform_comparison` |
| Classification of fixed right targets | `SpectrumOrder.boundary`, `many_one_boundary`, `exact_boundary` |
| Recovery and uniform quantifier order | `SpectrumOrder.compile_recoverable`, `universal_comparison` |

The formalization starts from the recursive tree definition of the lightface class. It does not include a proof of Kleene normal form from a separate syntax of second-order formulas. The reduction is a proof of existence of primitive recursive functions on finite presentations. It supplies no practical size bound for printing their outputs. The [planar results](Planar.md) address dimension two, including mixed comparisons. Closed convex realizations and uniform Medvedev reductions lie outside the scope of this proof.

See the [verification guide](README.md#full-verification) for the pinned sources, the individual axiom reports and the [combined kernel replay](ProjectReplay.log). These checks concern the stated Lean definitions. The draft has no independent peer review or claim of priority.
