# Uniformly separating presentations of the same path problem

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Main Lean theorem](UniversalGrowth.lean) · [Universal switch](UniformSwitch.lean) · [Quantitative bound](UniformEscape.lean) · [Definitions and background](PresentationCost.md)

## The result

For program $i$ let $A_i$ be the predicate allowing each finite binary list on which program $i$ diverges. Say $i$ is live if the set of infinite streams whose every prefix satisfies $A_i$ is nonempty. Let $D(i)$ assert that one such stream is computable. For a finite code $p$ let $E(p)$ assert the existence of an effective open convex realization in dimension three. These definitions are detailed in [PresentationCost](PresentationCost.md).

Use $G_e(j,p)$ for the enumerable graph given by halting of program $e$ on the encoding of the pair $(j,p)$. Impose only the following two requirements at every live $j$.

1. Some $p$ satisfies $G_e(j,p)$.
2. Every such $p$ satisfies $E(p)\leftrightarrow D(j)$.

There is no requirement on empty inputs. The graph may provide many answers to the same input. In particular the hypotheses allow an ordinary partial computable procedure that terminates on all live indices.

Two codes are considered equivalent here if, after identifying equal incidence columns, a permutation of the labels carries one codebook to the other. A codebook is a set of words, includes the empty set, and ignores repeated entries. Write $c(p)$ for the number of distinct columns and $r(p)$ for the number of distinct nonempty words.

**Uniform separation theorem.** There is a single primitive recursive function $Z(e,i,n)$ such that for every graph as above and every live $i$, the sequence $j_n=Z(e,i,n)$ has all the following properties.

* Its indices are distinct, and $A_{j_n}=A_i$ as predicates on **every** finite binary list.
* For $n\ne m$, no answer at $j_n$ is equivalent to any answer at $j_m$.
* For every $k$, the set of positions $n$ admitting even one answer $p$ with $c(p)\le k$ or $r(p)\le k$ has cardinality at most

$$
 B(k) = 2(k+1)2^{2^k}.
$$

Consequently, every interval of $B(k)+1$ consecutive positions contains a presentation where **all** answers exceed $k$ in both counts. In addition, both counts tend to infinity along every choice of answers, uniformly over the choices for the given $e,i$. The bound controls how many exceptional positions there are. It places no upper bound on their last position.

The theorem is [NameFamily.joint_escape](UniversalGrowth.lean). Its output property is [Incidence.Grows](UniformEscape.lean). The assertion of primitive recursiveness is internal to Lean using Mathlib's encoding conventions. The proof gives existence of program indices via the recursion theorem. It does not print a numeral for the fixed point.

## 1. Detecting two equal reduced codes

For reduced codes $p,q$, a possible certificate is the list of images of the labels of $p$. Check that they are in range and cover the labels of $q$. Then require each word of $p$ to be the preimage of some word of $q$, and each word of $q$ to have its preimage in $p$. The comparison includes the empty word. These are finite tests on the two tables and the proposed list. An actual surjection supplies a certificate by tabulating its values. Conversely a valid certificate defines a surjection $f$ giving precisely the specified codebook equality.

Every such surjection of reduced codes is injective. Two labels with the same image would be indistinguishable on every word. Thus the comparison detects equivalence, including under arbitrary renaming. It preserves $E$ by the [factorization theorem](PreserveIncidence.lean). See [CompareBooks](CompareBooks.lean).

A **collision** for two indices means that some answer at one is equivalent to some answer at the other. We can enumerate collisions uniformly in $e$ by waiting for both graph witnesses and checking the finite certificates. A primitive recursive map sends $e$ to an index for this comparison by specialization. This is `NameFamily.shared_index`.

## 2. One control program for all inputs

The switch in [EveryPresentation](EveryPresentation.lean) lets a presentation agree exactly with $A_i$ while a control program runs. If the control first halts at fuel $s$, it replaces the path problem after $s$ bits with a fixed target. A finite initial segment of any path for $i$ suffices to attach the target. Removing the first $s$ bits recovers the target path. For live $i$ and a live target, the changed problem remains live and has exactly the oracle spectrum of the target.

It would be enough for a fixed $i$ to select a target with the opposite value of $D(i)$. That proof, in [SeparateNames](SeparateNames.lean), leaves a dependence on the truth of $D(i)$. To obtain a single primitive recursive array, choose two fixed live targets $u,v$ with different values of $D$. A class with no computable member is given by the diagonal construction in [PresentationCost](PresentationCost.md). The other target can be full binary space.

For a proposed controller $c$ and a parameter $b$ coding the comparison program and $i$, construct a sequence of candidate indices. All candidates use the same control computation, namely $c$ on the paired input $(b,0)$. If it never halts, every candidate agrees with $A_i$. If its output is $w$, candidate $w$ switches to $u$ and every other candidate switches to $v$. For each finite input word the control simulation is bounded by its length. Its first successful fuel, when present, is recovered by bounded search. This makes the map from the proposed controller, $b$ and the position to a candidate index primitive recursive.

Now search for any two positions $m<n$ for which the comparison succeeds on the candidates at $n,m$, in that order. If found, return such an $n$. Dovetailing the finite simulations is sufficient. The search is partial recursive in $c,b$. Kleene's second recursion theorem gives a single controller $c$ realizing this search on its own candidates for every $b$. In Lean, `NameFamily.pick` provides the partial choice of a witness and `NameFamily.controller` applies `Nat.Partrec.Code.fixed_point₂`. The controller is fixed before the comparison program or original path index is supplied.

Suppose the search reports a collision and returns $n$ with witness $m<n$. Candidate $n$ then has the spectrum of $u$, while candidate $m$ has the spectrum of $v$. Both are live. Every allowable answer on one side must have the opposite value of $E$ from every allowable answer on the other side. This contradicts equivalence. Thus the control never halts, so the predicates remain exactly unchanged. Since any collision would have caused termination, all distinct positions are separated. An identical index at two positions would give a collision by the existence of an answer. Hence the indices are distinct.

The [universal switch](UniformSwitch.lean) is more general. It works for any enumerable comparison which excludes ordered pairs with the two indicated target spectra. The graph collision test is one such comparison.

## 3. Double counting from either side

Every reduced code with $j$ labels is a family of subsets of a $j$-element set. There are at most $2^{2^j}$ such families. This bounds the number of equivalence classes with at most $k$ distinct columns by $(k+1)2^{2^k}$. The estimate deliberately includes families that fail the empty-word convention or have repeated columns.

The same estimate holds when only the number of nonempty words is bounded. To see this, enumerate the $j$ nonempty words in an arbitrary order after reduction. Associate to each label the subset of positions where it occurs. Record the **set** of those subsets together with $j$. In a reduced code distinct labels have distinct subsets. If the records of two such codes coincide, match their labels by equal subsets. This is a bijection which preserves each enumerated word and also the empty word. It recovers the code up to equivalence. The case of no nonempty words works as well, including the possibility of zero labels. This transposed count avoids first bounding the number of columns by $2^k$.

For every exceptional position select a small witness. On either side of the count, equal records at distinct positions would give a forbidden collision. Adding the two bounds gives $B(k)$. Cardinality bounds all intervals simultaneously, and finiteness gives eventual escape. The proofs are `Incidence.transpose`, `record_bound`, `count_exceptions` and `every_interval` in [UniformEscape](UniformEscape.lean). $\square$

## 4. Interpretation

Even when the entire predicate on finite words is held fixed, a uniform valid procedure can be forced to emit mutually inequivalent answers of growing size. The dependence on the procedure's index is essential to the construction. There is no assertion here that one fixed sequence defeats all procedures, or that the individual path problem intrinsically needs a large representation. The proof uses no quantitative lower bound on the time needed to solve a geometric recognition problem.
