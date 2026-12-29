# A total compiler from forbidden-prefix indices to exact open convex codes

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Formal statement](ExactGeneration.lean) · [Computability proof](ComputableCompiler.lean) · [Run the examples](README.md) · [Geometric argument](Joint.md)

## 1. Statement and conventions

For a natural number $j$, decode $j$ as a Mathlib `Nat.Partrec.Code`. The program is a partial function of one natural number. A finite binary list $L$ is forbidden if that program halts on `Encodable.encode L`, regardless of the value returned. Let
$$
 P_j=\{g\in 2^{\mathbb N}:\ \forall n,\ \varphi_j(\operatorname{enc}(g{\upharpoonright}n))\uparrow\}.
$$
This definition tests the empty prefix as well. No monotonicity, totality or nonemptiness promise is imposed on the index.

The output is a pair $(m,A)$ of a natural number and a finite list of finite lists of natural numbers. The labels are $0,\ldots,m-1$. The code consists of the subsets of these labels specified by the rows of $A$, together with the empty set. This last convention is built into `NeuralCode.Realizes`. A realization in dimension $d$ assigns an open convex subset of $\mathbb R^d$ to each label, with **exactly** these membership patterns over all points. An effective presentation enumerates labeled rational open balls whose unions give those sets. A relative presentation permits the indicated oracle.

**Theorem 1.** There is a particular executable function $G$ from natural numbers to the above pairs for which all of the following hold.

* $G$ is computable as a function with values in the ordered list representation. All entries of each row are below the printed label count.
* For every $j,d$, ordinary realizability of $G(j)$ in dimension $d$ is equivalent to $d\ge3$ and $P_j\ne\varnothing$.
* For every $j,d,Y$, realizability relative to $Y$ is equivalent to $d\ge3$ and the existence of an element of $P_j$ computable from $Y$. In particular effective realizability is equivalent to $d\ge3$ and existence of a computable member.
* If $P_j$ is nonempty then every realization has the fragmented atoms and nonsemianalytic crossings specified in `NeuralCode.Geometry`. If $P_j$ is empty then no dimension admits a realization.

The function is [`ExactCompiler.generate`](ExecutableBoard.lean). [`ExactCompiler.verified`](ComputableCompiler.lean) combines `Computable generate` with `∀ j, ExactBoard.Correct j (generate j)`. [Primitive recursion](Primitive.md) strengthens this for the same ordered list. [Two-sided counts](SlotWindow.md) concern its distinct rows and columns, and [a different padding rule](Recovery.md) allows recovery of the input from reduced width alone. The output bound is `ExactCompiler.bounded`. The statements with explicit input and output predicates appear at the end of [ExactGeneration](ExactGeneration.lean).

## 2. Calibration without input data

The geometric reduction in [the companion note](Joint.md) needs a rational chart, a common threshold on the exterior progressions and a surjective printing convention. The [fixed stencil](ConcreteCalibration.lean) uses width $1/10000$, parameters $64$ and $33554432$, twenty machine multipliers and the extra relay multiplier $73$. The check for duplicate rational covectors preserves membership by [`Stencil.mem_unique`](RadixDirections.lean). All proofs apply to the resulting order. The specification allows label permutations between implementations.

Three successive pivots must avoid the zero sets of the nonzero forms left at the corresponding stages. We describe the rational construction because checking triples explicitly would already be expensive. Clear the six denominators of each covector and bound the absolute integral coefficients by $B$. Perturb a normal direction by six basis digits in radix $t>B$. Clearing the powers of $t$ in a zero reading forces the last digit to be divisible by $t$. Its absolute value is less than $t$, so it is zero. Iteration forces all six digits to vanish. Thus a zero reading at a pivot can occur only for the zero form.

After elimination one can clear the pivot denominator by a cross product. [`Radix.eliminate`](RadixDirections.lean) bounds the integral representative of each residual form by a function of the old height and the current radix. Repeat this bound twice to choose the other two radices. This certifies all three pivot conditions at once, including dependent input tuples. Each radix is at least $2^n+1$ at search stage $n$, so the perturbed directions converge to the reference directions.

The [first search](PerturbedChart.lean) tests the required positivity condition on those directions. The neighborhood lemma and convergence guarantee termination. For the selected triple the second search doubles a spatial cutoff until every relevant face is retained. There are finitely many faces and each one present has a finite witness. Both searches use proved decidable predicates. The existence proofs justify termination, and only the natural-number search and rational operations are executed.

## 3. A common stopping test for joint readings

For each vector of starting addresses and strides in the explicit finite bounds, substitute $m_i+t d_i$ into the geometric tests. The finite list of signals includes the roof, covector signs, exceptional regions, activity, centering and panel tests for both possible truth values of each color comparison. A color choice is a Boolean substitution after measuring a point.

At a node of the [sign search](JointPatterns.lean) let $D$ be the conjunction of answers already chosen. Eliminate the three spatial variables from $D$. The [ray decision](ExecutableRay.lean) supplies a cutoff and the eventual truth value of the existential statement. If that truth value is false, discard the entire subtree after its cutoff. Otherwise descend through both choices for the next signal and take the maximum of their cutoffs and the cutoff for $D$. At a leaf the cutoff of $D$ suffices.

Induction on the remaining signals proves that two parameter values above the resulting bound have identical realizable answer vectors. The inductive statement transports **one point with all its readings together**. One cannot replace it by separate witnesses for each signal. The maximum over the finite collection of address arrays gives $C$. This maximum is computed without the input program and before any path or infinite layout is chosen. [`ExactCompiler.compatible`](ExactGeneration.lean) translates the result into the stability condition used in the exterior theorem.

## 4. Selecting the input row

Write $B$ for the required box bound obtained from $C$ by [`ExactCompiler.boxSize`](ExecutableBoard.lean). Set
$$
 b=\max\left(2,\left\lfloor\sqrt{\lfloor\operatorname{log2}(B)/2\rfloor}\right\rfloor+1\right),
 \qquad e=\operatorname{pair}(j,b).
$$
Here `log2` is the natural-number operation, with value zero at zero. The pairing function has $e\ge b^2$, so $e\ge4$ and $2e>\operatorname{log2}(B)$. The interior radius $N=64\cdot4^e$ therefore covers $B$, and the first coordinate of the unpaired row is still $j$. [VariablePadding](VariablePadding.lean) allows the atlas argument to use any row satisfying just these inequalities and the decoding identity.

The point of this padding choice is that the paired coordinate depends on the bit length of the bound. The integer $B$ itself is still extremely large.

## 5. Rendering and exactness

For every possible interior address array up to $2(N+1)+2$, test for a joint snapshot in the box. A snapshot records the answers at one point. At an active probe the center inequalities identify the integer address uniquely. Inactive probes need no address information. At the chosen row, repeated prime division recovers the machine coordinates of any interior address. [`PrefixMachine.ink_ok`](NumericalTiles.lean) identifies the returned tile with the infinite board's prescribed background there. Slot $a$ uses the test for equality with the corresponding power of the input multiplier.

The exterior has two parts. Where all probes are inactive, the renderer tests the complement of the box directly. Otherwise it enumerates the nonempty sets of active probes and the bounded regular progressions described in [the exterior theorem](Joint.md). It groups equal ratios using $d_i m_j=d_j m_i$. Each group is fitted with its own feasible sheet. Only the finite positions needed by the readout are stored, and the [local edge test](SparseLayer.lean) verifies legality. [ParallelPaint](ParallelPaint.lean) proves soundness and completeness of the grouping. The geometric snapshot for these choices is taken at the common parameter $C$. With the input slots inactive the readings lift to full words.

The [rendering theorem](NumericalBoard.lean) identifies the union of these three enumerations with the specified image. By the simultaneous insertion theorem, when there is a path the image can be realized by one board. In the reverse direction any realization of the printed table yields a path, so no extra test for emptiness is needed before printing. The realized table includes the implicit empty word under the calibration and padding conditions. [`ExactCompiler.faithful`](ExactGeneration.lean) proves the two inclusions between the printed rows and the required patterns using a surjective map from physical to abstract labels.

## 6. Computability of the actual list

A proof that there exists *some* computable selector would not identify the sequence of rows produced by this program. We also prove that the exact list in Theorem 1, including repetitions and the enumeration order, is computable in Mathlib's sense.

The address arrays, signs and intermediate tables can involve functions for which we have no encoding by natural numbers. We pass a list-valued continuation through the finite iterator. For a fixed alphabet this needs computability only at each fixed value of that alphabet. For a variable integer range use primitive recursion on its length, appending the next value of the continuation. Induction on the finite set of keys then treats all arrays of bounded integers. The induction permits computable reparameterizations of the input and assumes each cell of the array is individually computable. See [OrderedSweep](OrderedSweep.lean).

For [one row](OrderedLabels.lean) the traversal visits a fixed initial catalog, followed by $e+1$ slots each of the same finite size. A label in slot $u$ with offset $v$ has index $a+v+b u$ for initial size $a$ and slot size $b$. The Boolean readings and these indices suffice to recover the row in order. The [pruning tests](CheckedScan.lean) at every node are computable by the field decision procedure. The branches update a fixed answer function and retain the induction hypothesis. At fixed geometric data the exterior templates are finite and independent of the input. For the interior, each color comparison is computable using the background theorem. This proves computability even as the radius and slot count vary. Finally the calibrated chart, cutoff and padding coordinate are fixed for the chosen stencil. Composition with the primitive recursive paired row gives [`ExactCompiler.generate_comp`](ComputableCompiler.lean).

## 7. What can run in practice

The [full implementation](FullCode.lean) also provides sound shortcuts. A failed finite frontier gives a three-label code with no realization. This preserves every conclusion of Theorem 1, since the geometric assertion has a nonemptiness premise. A certified computable path instead allows a four-label code containing exactly the proper subsets of four labels. This second shortcut preserves the three realization spectra. Its half-space realization does not satisfy the additional crossing promise. The interfaces `strong` and `compile` distinguish these two uses. [The prefix analysis](FiniteProfiles.md) explains the certificates, including an input that forbids a nonempty proper cylinder. The [normalization and size theorem](PresentationCost.md) explains why uniformly small outputs cannot be expected even for a single fixed language presented in different ways.

The bounded tests in [ProbeBoard.log](ProbeBoard.log) report 133841 initial covectors, 12684 after exact deduplication, and height 268435462. The finite tile catalog alone has $9^{20}2^{866}$ entries, comprising twenty nine-valued positions, two $20\times20$ Boolean tables, one flag, 55 local pins and ten reference bits. Random access to an entry does not make enumeration of the entire catalog feasible. Even the label count for trial row $4$ has floor base-two logarithm 943. That trial row is a size diagnostic and carries no assertion that it is sufficiently padded.

The Lean checks prove totality and the displayed specifications in the mathematical model of unbounded finite computation. The examples execute finite subroutines and certified short branches. No general-case incidence table was materialized. Machine resources, printing, the runtime implementation and JSON formatting are outside the kernel proof.
