# Primitive recursion for the exact compiler

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Construction and hypotheses](Generation.md) · [Main Lean theorem](PrimitiveCompiler.lean) · [Interfaces](PrimitiveInterfaces.lean) · [Prescribed growth](PrescribedGrowth.lean)

## The result

Let $G$ be the actual ordered-list program in [ExecutableBoard](ExecutableBoard.lean), using Mathlib's coding of finite lists and products. For every index $j$ the [correctness theorem](ExactGeneration.lean) describes ordinary, effective and oracle-relative realizations in **every** dimension. It also states what geometry is forced when the path class is nonempty.

**Theorem 1.** $G$ is a primitive recursive function. The same holds for incidence normalization, for the normalized compiler and for the versions taking an additional finite search budget. The two-argument assertions are joint in the program and budget. The compact positive shortcut has the spectrum guarantee only.

The principal Lean statements are `ExactCompiler.primitive_verified`, `primitive_normal` and `primitive_budgeted`. The first of these combines `Primrec generate` and `∀ j, ExactBoard.Correct j (generate j)`. Its proof preserves list order and multiplicities.

There are two different issues here. The executable computes its chart and exterior threshold by terminating searches. These fixed values are independent of $j$. In the proof of primitive recursiveness as a function of $j$ they can therefore be used as constants. This argument gives no primitive recursive bound for finding such constants **uniformly in a varying geometry**. Nor does it bound actual runtime by a useful polynomial.

## 1. Real tests with a varying input

A family of real terms is admissible if one can produce a stack program by primitive recursion in the input, and, on every real point and stack, the program pushes that term without changing the rest of the stack. A test uses the bit of its truth value. Fixed real expressions supplied by the rational chart use a constant program. For a varying natural number use the literal program constructor. Concatenation with a fixed final instruction handles a binary operation. The stack invariant ensures that the second operand can be produced with the first already on the stack. This gives arithmetic, comparisons and Boolean operations, including finite conjunction and disjunction over any fixed finite type. See [BoundedField](BoundedField.lean).

For the spatial existence tests, add an unused real coordinate $t$. The existence of a witness $x$ for $P_j(x)$ is equivalent to

$$
\forall M\in\mathbb R\quad\exists (t,x)\qquad M\le t\ \land\ P_j(x).
$$

One implication sets $t=M$. The other specializes to $M=0$. The existing `FieldProgram.unbounded_primitive` procedure applied to the generated stack program therefore decides this test by primitive recursion. The equivalence with the Boolean pruning test used at runtime is `TracePR.Checked.decided` in [PrimitiveScan](PrimitiveScan.lean). Only the truth value of the pruning test has to be reproduced.

## 2. Ordered enumeration

A finite search may pass values of a type with no chosen numerical encoding. For an iterator $I$ and a continuation $g$, track the **list** formed by concatenating the values of $g$ in traversal order. For a fixed iterator prove the claim by induction, using the hypothesis at each fixed element. For a varying integer interval, list range and concatenation of the mapped lists are primitive recursive.

For tables of bounded integers, induct on the finite list of keys. The induction statement allows a change of input by any primitive recursive map and an initial array whose value at each fixed cell is primitive recursive. After choosing a new digit, the new input consists of the previous input and the digit. At one fixed key the entry is that digit, and at each other key the old hypothesis applies. This proves the result for the table iterator, without encoding a function as a natural number.

For the physical labels the initial list is fixed. A slot with index $u$ contributes a fixed-length block, and the position of offset $v$ is $a+b u+v$ for fixed initial length $a$ and block length $b$. Use the membership bit to include this position or append nothing. [PrimitiveRows](PrimitiveRows.lean) computes the exact row this way.

The sign scan has a fixed finite list of questions. At a failed node the answer is the empty list. At a live node append the two answers in order, strengthening the test respectively by the next question and by its negation. At a leaf use the continuation for the fixed assignment. This proves primitive recursiveness for the entire scan. The exterior parameters are fixed. The interior address bounds depend on the input through a primitive recursive radius and fit the varying-table argument.

## 3. The finite background

For a map into a fixed finite set, require the inverse image of each singleton to be primitive recursive. This property passes to pairs by conjunction and to finite families by a finite conjunction. An arbitrary fixed map between finite alphabets preserves it by a finite disjunction over the relevant fiber.

For the mock tile, the prime valuations of an address are primitive recursive. The capped coordinate at each port uses the minimum with eight. Two Boolean matrices use strict comparison and the test whether one coordinate is the successor of another. The activation bit compares the row valuation to the chosen row. The local pins and reference bits of the off table are constant. These facts give the property for the whole tile. The relay layer adds three exact-address flags and four band tests. The theorem `background_pr` transfers this result to the finite alphabet used by the executable.

Composing [the printing theorem](PrimitiveScan.lean) with these color predicates proves `output_pr` for any fixed chart and cutoff. The input row is a pairing with a constant. Composition proves Theorem 1. Filtering, deduplication, label renumbering and the finite proof searches in the compact interfaces all use primitive recursive list operations.

## 4. Prescribing growth while fixing the input language

Write $c(p)$ for the number of distinct incidence columns and $r(p)$ for the number of distinct nonempty words. Both counts are primitive recursive. For the first use the label count after incidence reduction. For the second, filter out the empty row after reduction. Each remaining row has strictly increasing entries and there are no repeated rows. Two such rows defining the same subset are equal. Preimage under a surjective label map gives a bijection on the nonempty words of the two presentations.

**Theorem 2.** Given any primitive recursive $h$, there is a jointly primitive recursive function $z(i,n)$ such that for every live $i$ and all $n$ the allowed predicate of $z(i,n)$ is literally the allowed predicate of $i$. The normalized compiler on $z(i,n)$ has $c>h(n)$ and $r>h(n)$ and satisfies the full specification for $i$.

Apply the [uniform separation theorem](UniformSeparation.md) to the single-valued graph of the normalized compiler. Among the first $2(k+1)2^{2^k}+1$ positions there is one where both counts exceed $k$. A bounded greatest-witness search with $k=h(n)$ selects such a position. This is a primitive recursive bound on the **position**. It puts no useful small bound on the resulting integer program index. Equality of allowed predicates transfers the correctness statement. The formal result is [grows_as_requested](PrescribedGrowth.lean). The proof of the underlying fixed point is existential, so this corollary does not print a numeral for its index.
