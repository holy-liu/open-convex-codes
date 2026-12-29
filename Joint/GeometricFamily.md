# Simultaneous degrees on a recognizable family of geometric codes

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Increasing indices](IncreasingIndices.lean) · [Pair classification](PairClassification.lean) · [Geometric promise](GeometricFamily.lean) · [Compiler family](Recovery.md)

## 1. The two statements

Call two finite tables equivalent if they become isomorphic after identifying equal incidence columns. All codebooks include the empty word. Rows have set semantics. Equivalence is denoted by $\sim$. The [bounded comparison algorithm](OrbitRecognition.lean) is primitive recursive on the ordered list representation. Let $\mathcal O$ be the equivalence closure of the outputs of the recoverable compiler $D$.

**Theorem 1.** For predicates $A,B$ on the natural numbers the following conditions are equivalent.

* A computable map into $\mathcal O$ realizes the answers $A$ and $B$ to the ordinary and effective open convex realization questions in dimension three.
* $A$ is co-c.e., $B$ is $\Sigma^0_3$, and $B\subseteq A$.
* There is a primitive recursive family $F$ of normalized members of $\mathcal O$, strictly increasing in the number of distinct columns, with these guarantees for every $p\sim F(n)$ and every $d$.

$$
\begin{aligned}
 \operatorname{Ordinary}_d(p)&\ \longleftrightarrow\ d\ge3\ \land\ A(n),\\
 \operatorname{Effective}_d(p)&\ \longleftrightarrow\ d\ge3\ \land\ B(n).
\end{aligned}
$$

The equivalence closure of this family has a primitive recursive membership test. A primitive recursive decoder recovers $n$ from every equivalent presentation. If $A(n)$ holds, every realization satisfies the fragmented-atom and nonsemianalytic crossing conditions in `NeuralCode.Geometry`.

See `InputFamily.pair_classification`. Compare the earlier unrestricted classification in `PairedRecognition.lean` inside the dependency archives. That theorem allows any $\Sigma^0_2$ ordinary predicate. In the present theorem the co-c.e. limit comes from the chosen family of codes, and the construction gives a stronger form of the reducing map.

**Theorem 2.** One fixed primitive recursively recognizable subset $\mathcal H\subseteq\mathcal O$, closed under $\sim$, has the following properties.

* Every member has an ordinary realization in every dimension at least three, none below three, and satisfies the geometric conditions above.
* For each fixed $d\ge3$ the set of members of $\mathcal H$ with an effective realization in $d$ is $\Sigma^0_3$-complete. The set of members with no effective realization in $d$ is $\Pi^0_3$-complete. The same assertions hold with the dimension unrestricted.
* The hardness reductions are primitive recursive and send different inputs to inequivalent tables. For natural-number sources the number of distinct columns increases strictly with the input. In either case all outputs belong to the promise class, even on negative instances.

The last two recognition sets exclude inputs outside $\mathcal H$. The assertions therefore concern ordinary total decision problems as well as hardness under the promise. See `geometric_classification`, `reduce_yes` and `invariant` in [GeometricFamily](GeometricFamily.lean).

## 2. Monotone compilation of prefix predicates

Let $Q(n,L)$ be a uniform predicate with c.e. complement, with $L$ a finite binary list. A single partial recursive program $c$ on paired inputs halts precisely upon rejection. Specialize its first argument by the actual Mathlib constructor

$$
 c.\operatorname{curry}(n)=
 \operatorname{comp}(c,\operatorname{pair}(\operatorname{const}(n),\operatorname{id})).
$$

The encoding of $\operatorname{const}(n+1)$ strictly exceeds that of $\operatorname{const}(n)$, by its recursion as composition with successor. Pairing is strictly increasing in either coordinate with the other fixed. Applying the two outer constructors therefore gives a strictly increasing, primitive recursive map $n\mapsto j_n$ with allowed predicate $Q(n,\cdot)$. This proves `InputFamily.indexing`, including equality on finite words that need not lie on any infinite path.

## 3. Separating existence from computable existence

Use the binary extension problem proved in `BinaryExtension.lean` in the pinned dependencies. For any $\Sigma^0_3$ predicate $B$ it supplies a computable family of partial functions $c_n$ with the following property. The binary function $g$ must satisfy $g(i)=\operatorname{flip}(v)$ whenever $c_n(i)$ returns $v$. This always has a solution because a defined coordinate has a unique forced bit. A computable solution exists exactly when $B(n)$ holds.

Define $Q(n,L)$ by requiring $A(n)$ and consistency with every forced bit at a position shorter than the length of $L$. Its complement is c.e. A witness is either evidence against $A(n)$ or an index, an output value and a finite evaluation stage certifying a disagreement. This is formalized using `Code.evaln_complete` and `Code.evaln_sound`.

An infinite branch must satisfy the first condition even at the empty list. Testing the prefix of length $i+1$ recovers each forced bit. Conversely, a solution gives all the required prefixes when $A(n)$ holds. Computability of a binary function is equivalent to computability of its zero-one sequence relative to the constant-zero oracle. Consequently the two branch predicates are $A(n)$ and $A(n)\land B(n)$. The latter simplifies to $B(n)$ under the inclusion hypothesis. This proves [gated_indices](IncreasingIndices.lean).

Although the family of partial functions was given only computably, it occurs *inside* the c.e. rejection test. The external numerical map producing a program index uses only specialization of a fixed program. That is why its dependence on the input is primitive recursive.

## 4. Transfer and the converse

Set $F(n)=D(j_n)$. The [width theorem](Recovery.md) gives strict monotonicity. The quotient invariance theorem transfers all geometric and realization claims to equivalent presentations. For a candidate table with $m$ distinct columns, search $0,\ldots,m$ for the greatest $n$ of equal reduced width. This recovers $n$ on the image since the width is strictly increasing. Check equivalence to $F(n)$ to recognize the image up to $\sim$.

Conversely, given any computable map into $\mathcal O$, recover its prefix index. Absence of infinite paths is witnessed at a finite stage by emptiness of the surviving frontier. The [frontier test](UniformStage.lean) is primitive recursive in the index and stage. Thus the complement of $A$ is c.e. The unrestricted upper bound for effective recognition gives $B\in\Sigma^0_3$ by computable precomposition. An effective path is a path, giving $B\subseteq A$.

## 5. A single promise class

Take $A$ identically true and $B$ equal to the fixed universal $\Sigma^0_3$ predicate in `Promise.lean`. Let $\mathcal H$ be the equivalence closure of the resulting family. The universal predicate has columns $n\mapsto\operatorname{pair}(i,n)$ for all $\Sigma^0_3$ tests, as follows by applying its column lemma to a predicate read on the second coordinate. Pairing with fixed $i$ preserves strict increase. Thus a single family handles all tests, and every subfamily obtained this way still has a bounded decoder and a primitive recursive membership test.

For the upper bounds, first check membership in $\mathcal H$. Inside it, the effective answer for every dimension at least three equals the universal predicate on the decoded index. The positive recognition set is an intersection with a primitive recursive predicate. The complement of the gap set is the union of the universal test and failure of membership. Both expressions are $\Sigma^0_3$ by direct manipulation of the primitive recursive matrix. For hardness on arbitrary primcodable types, use the encoding of the source and its total default decoder on nonempty types. Distinct encodings give inequivalent outputs.

The formal proof establishes existence of the specialized family by the partial-recursion indexing theorem. It does not print the program number for the universal column or a list of gigantic examples. The executable compiler and the width decoder, which take program numbers as inputs, are separate explicit definitions.
