# How much can a different index cost?

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Switching argument](EveryPresentation.lean) · [Incidence reduction](ReduceIncidence.lean) · [Preservation of realizations](PreserveIncidence.lean)

## 1. The lower bound applies separately to every live predicate

Let $A_i(L)$ mean that program $i$ diverges on the code of the finite binary list $L$. A path is an infinite binary stream all of whose finite prefixes, including the empty one, satisfy $A_i$. Call $i$ **live** if there is a path, and write $D(i)$ if there is a computable path. Let $E(p)$ mean that the finite code $p$ has an effective open convex realization in dimension three.

**Theorem 1.** Suppose $F$ is a total computable map from indices to finite codes, and

$$
E(F(j))\ \longleftrightarrow\ D(j)
\qquad\text{for every live }j.
$$

Fix any live $i$. For every $N$ there is a $j$ with $A_j=A_i$ on **all finite lists** such that $F(j)$ has more than $N$ labels.

The quantifiers matter. The predicate is fixed before $N$ is chosen. Agreement extends to words with no infinite continuation. The reduction only needs to respect one Boolean question on live inputs. The conclusion concerns a uniform algorithm applied to many descriptions of a problem. It gives no lower bound on the smallest realization of one chosen instance.

### A switch with a late starting time

Fix live indices $i,b$. For a control program $x$, write $H(x)$ for halting on input zero. On a word $L$ of length $n$, evaluate the control with fuel $n$. If no halt is seen, keep $A_i(L)$. If halting was first seen at fuel $s\le n$, use $A_b(L[s:])$ instead. The first success is positive and can be recovered by adding one to the greatest unsuccessful fuel up to $n$. Bounded evaluation is monotone in its fuel. The map selecting the test and its argument is primitive recursive. Thus the new forbidden words form a uniformly computably enumerable family. Specialization gives a primitive recursive index map $x\mapsto f(x)$.

If $H(x)$ fails, $A_{f(x)}=A_i$. Otherwise a path must follow the old rules at lengths strictly below $s$, and its tail from $s$ on must be a path for $b$. Deleting $s$ bits gives the second path. Conversely, fix any path for $i$, use its first $s$ bits and append a path for $b$. This needs only a finite constant from the old path even if the entire old path is noncomputable. Relative to each oracle, the changed class therefore has a computable member exactly when the class for $b$ does. Both alternatives are live. See `PathSplice.substitute`.

For a target with a computable path one can use full binary space. A live target with none is obtained by requiring bit $n$ to disagree with the value of program $n$ on input $n$ whenever that value is a bit. Violations are enumerable. The stream taking value 1 exactly when this computation returns 0 witnesses nonemptiness. A computable binary stream has an index for its own values and fails the requirement there. Taking a target of opposite status yields `PathSplice.flip`. This choice is made for fixed $i$ and does not decide $D(i)$.

### Why a sound enumerable test cannot cover this fiber

Let $B$ be a computably enumerable predicate such that for every live $j$, $B(j)$ implies $D(j)\leftrightarrow D(i)$. If $B$ held on all presentations of $A_i$, then $B(f(x))$ would hold precisely when $x$ does not halt on zero. This contradicts non-enumerability of the complement of the halting problem. This is `PathSplice.evasion`.

For fixed $N$, the predicate saying that $p$ uses at most $N$ labels and $E(p)\leftrightarrow D(i)$ is primitive recursive. With a fixed label bound there are only finitely many abstract tables. Membership of a given word can be checked by a finite scan, and the finitely many truth values can be hardwired. This is an existence argument for each fixed bound. It supplies no algorithm to produce the truth tables as $N$ varies. Apply the preceding argument to the inverse image under $F$. A presentation outside the test must violate the label bound. This proves `PathSplice.width_on_every_fiber`. $\square$

## 2. Removing repetitions preserves the realization problem

An instance $p=(m,L)$ has labels $0,\ldots,m-1$. Each listed word denotes the subset of in-range labels it contains. The codebook also contains the empty word. Two labels are equivalent when they occur in exactly the same words. The [primitive recursive map](ReduceIncidence.lean) `Incidence.reduce` keeps one representative of each distinct column, maps each row to the increasing list of its new labels, and removes repeated rows. It drops out-of-range entries. Its label map $f$ is surjective and the old codebook is precisely the family of preimages of the new words under $f$.

**Theorem 2.** For every dimension and every oracle, reduction preserves ordinary, effective and oracle-relative realizability in both directions. The forced geometric conclusions of the construction pass to the reduced code.

Indeed, pulling a realization back along $f$ duplicates the corresponding open sets and pulls its membership patterns back. In the other direction, points cannot separate equivalent labels, so those labels have identical open sets in every realization. Choosing one label in each fiber factors the realizing family through $f$. The finite reindexings preserve enumerations of rational balls. For geometry, any nonempty old atom has a word which is a preimage, and that atom agrees with the corresponding reduced atom. The two distinct labels in a crossing have witnesses separating their sets and therefore survive as distinct labels. See [QuotientMap.factor, oracle and geometry](PreserveIncidence.lean). $\square$

Consequently Theorem 1 applies also to the computable composition of reduction with $F$. Large outputs cannot be explained solely by duplicate columns.

## 3. Both sides of the incidence matrix must grow

For a code $p$, let $c(p)$ count distinct incidence columns and let $r(p)$ count distinct nonempty words. These numbers ignore the order and multiplicity of the listed words. The implicit empty word distinguishes no columns. The [semantic counting lemmas](SemanticGrowth.lean) give

$$
\operatorname{labels}(\operatorname{reduce}(p))=c(p),
\qquad c(p)\le 2^{r(p)},
\qquad r(p)+1\le 2^{c(p)}.
$$

The equality follows from the fibers of the surjective label map. The first inequality regards each column as a subset of the nonempty words. For the second, every actual word is the preimage of a word in the reduced table, and the empty set occurs as well. Applying Theorem 1 to the composition with reduction at bound $\max(N,2^N)$ shows that **both** $c(F(j))$ and $r(F(j))$ exceed $N$ at the same presentation. See `Incidence.semantic_growth`.

[Uniform separation](UniformSeparation.md) goes further. One primitive recursive array of presentations works uniformly for all live inputs and all valid enumerable output relations. Along each sequence the reduced codes are pairwise nonisomorphic, and the number of positions permitting a small code has an explicit bound.

## 4. A normalized executable

[NormalCompiler](NormalCompiler.lean) defines `ExactCompiler.tidy` by applying the incidence reduction to the [general compiler](Generation.md). The result has distinct columns and no repeated rows. Each row is strictly increasing and contains only valid label indices. The theorem `total_normal` proves computability, these structural claims and the full correctness specification, including the additional geometry for live inputs. The budgeted variant `tidyAt` has the three realization spectra. The result is normalized with respect to repetition, with no claim of a canonical ordering up to permutations of labels.
