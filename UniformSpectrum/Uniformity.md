# A uniform index theorem for open convex neural codes

**Research draft prepared for Zhipeng Liu · Developed with OpenAI Codex · December 2026**

## Abstract

A single total computable function takes a program enumerating forbidden binary prefixes to a finite exact open convex code. An oracle presents a realization of the resulting code in dimension $d$ precisely when $d\ge3$ and it computes a path avoiding the forbidden prefixes. Empty classes are allowed. The construction represents Muchnik comparison by inclusion of realization spectra. We also show that every such selector must use unboundedly many labels even on indices forbidding no prefixes. For this last conclusion correctness on nonempty classes in the computable case in dimension three suffices.

## 1. Statements and conventions

The input $i$ denotes a partial recursive program. Its halting domain on encodings of finite binary strings is the set of forbidden prefixes. Put
$$
 P_i(s)\iff\varphi_i(\ulcorner s\urcorner)\uparrow,\qquad
 [P_i]=\{g\in2^{\mathbb N}:\forall n,\ P_i(g\upharpoonright n)\}.
$$
We test the empty prefix too. The admissible strings themselves need not form a tree. The concrete encodings are in [UniformSpectrum](UniformSpectrum.lean). [SpectrumOrder](SpectrumOrder.lean) proves that every co-c.e. predicate on finite strings has such an index. For a uniformly co-c.e. family $P(x,s)$, a primitive recursive function $j$ gives $P_{j(x)}=P(x,\cdot)$. Compose a semidecision procedure with the decoding of a paired input and specialize its first argument by program substitution.

An instance consists of a finite number of labels and a list of words. Add the empty word, discard out-of-range indices and interpret words as sets. All incidence patterns at points of the ambient Euclidean space must occur in the list and every listed pattern must occur. Let $R_d(C)$ mean ordinary realizability by open convex sets. Let $E_d^Y(C)$ require in addition a single partial program relative to $Y:\mathbb N\to\mathbb N$ enumerating the rational balls of all labels with their tags. The zero oracle gives ordinary computable enumerations. See [definitions](RecognitionTypes.lean) and [the oracle convention](OracleModels.lean).

**Theorem 1.** There exists a total computable $F:\mathbb N\to\mathrm{Instance}$ such that, for every $i,d,Y$,
$$
\begin{aligned}
 R_d(F(i)) &\iff d\ge3\ \land\ [P_i]\ne\varnothing,\\
 E_d^Y(F(i)) &\iff d\ge3\ \land\ (\exists g\in[P_i])\ g\le_T Y.
\end{aligned}
$$
The output has the additional geometric properties in [GeometryTheorems](GeometryTheorems.lean) whenever the class is nonempty. The formal result is `NeuralCode.uniform_path_spectrum`. Theorem 1 fixes one function for all indices. The previous [spectrum argument](PathSpectra.md) chose a maximal finite image for each class separately. That choice could retain information about which class had been specified.

**Theorem 2.** Write $P\le_w Q$ if every member of $[Q]$ computes a member of $[P]$. The function in Theorem 1 satisfies
$$
 P_i\le_w P_j\quad\Longleftrightarrow\quad
 \forall Y,d,\ E_d^Y(F(j))\Rightarrow E_d^Y(F(i)).
$$
The forward implication follows by transitivity. For the converse use $d=3$ and take the oracle to be any path in $[P_j]$. Thus comparison is preserved and reflected. Equivalent indices may give different finite codes.

**Theorem 3.** Let $G$ be any total computable function with the property that for every nonempty $[P_i]$, the code $G(i)$ is effectively realizable in dimension three exactly when $[P_i]$ has a computable member. For every $N$ some index $i$ forbids no binary string at all and $G(i)$ has more than $N$ labels. In particular the label count cannot depend solely on the class. The theorem measures the output of a uniform reduction. An individual class may have a much smaller representative.

## 2. A fixed family with an optional root

We prove the family version for an arbitrary uniformly co-c.e. predicate $P(x,s)$. The number $e$ of a layer encodes $x$ as the first projection of a natural pairing. We will choose the second projection as a large constant. The same finite apparatus handles all layers.

Use the quadratic system over $\mathbb F_2$ from [TreeEquations](TreeEquations.lean). A variable marks each binary string. The root is marked, two siblings have product zero and their sum is the parent. Every forbidden string is forced to zero. These constraints pick out a single infinite path. In the quadratic presentation the root also acts as a multiplicative unit in the sum equation.

In [GatedSquares](GatedSquares.lean) we replace the one inhomogeneous equation demanding the marked root by the tautological zero-variable constraint. All other equations retain their original form. Call the resulting system $Q_e$. Its coefficient indices depend primitive recursively on the layer and the equation number. Every $Q_e$ has the all-zero solution, including when the class is empty. Once the root value is one, the original equations and the new ones agree. The two conversions between marked solutions and paths preserve access to the values of the sequence. We use the earlier positive-information formulation, where each fibre of a finite-valued sequence has an enumeration by finite positive evidence from a set $A$.

Set $m=e+1$. Each variable is the sum of $m$ shares. The square construction in [the earlier paper, Section 4](PathSpectra.md#4-bounded-observations-can-be-preserved) gives a sequence of records over a fixed alphabet and a primitive recursive pair test. Each equation is spread over $m^2$ vertices. Local edge differences sum to its contributions. Along with the raw data, records contain local readings and partial sums. We use three facts proved in [SquareAccess](SquareAccess.lean) and [SquareDecode](SquareDecode.lean).

1. Every sequence passing the pair test gives a solution by summing raw shares.
2. A solution can be encoded canonically with all its weight in column zero. The correcting edges are computable from the solution. With the root marked, its raw shares are $1,0,\ldots,0$.
3. Given a canonical sequence, any $s$ of its records can be kept unchanged while moving to a prescribed new solution whenever $3s<m$. The new sequence is available from that solution. The finitely many retained values can be constants.

The last fact allows an activated layer to be imitated locally by a computable layer. The imitation need not preserve the marked root globally.

## 3. Selecting a layer without revealing a path

Let $p_0,p_1,p_2,\ldots$ be the distinct prime factors used by the board. At a positive integer position, their exponents provide coordinates. The first coordinate chooses the layer, the next two choose the indices of two letters being compared. Define
$$
 H_e=p_0^ep_1^e,\quad s_e=e+H_e,\quad
 n_e=s_e^2(2(s_e+1)^2+2),\quad
 D_e=e+4(n_e+2)+4 .
$$
Write $C$ for the canonical record sequence of a layer. At letter index $j$ store three entries.

* A flag records $j<e$.
* A second flag records $j\le e$ and that raw share $j$ of the root equals the required bit.
* The record is blank for $j<D_e$ and equals $C(j-D_e)$ afterwards.

The pair test enforces the first flag, checks the implication from the second flag to the corresponding delayed raw value and implements all old record comparisons on the delayed tail. Equality is forced on the diagonal. The two coordinate directions therefore carry copies of the same sequence. Full runs use the flags just defined. In arbitrary extracted runs the one-way test suffices.

The finite input requests a signal at the cell $p_0^e$. While the first flag holds, the signal must propagate in the second coordinate. At every signalled cell the second flag is required. In the canonical drawing the signal is confined to $p_0^ep_1^j$ with $0\le j\le e$. Its last occurrence tests the last share. All layers can run the ordinary pair checks simultaneously. The marker at the initial board site is exempt from the new signal rule. The chosen layer is positive.

A presentation of any realization gives access to the requested sequence by the calibrated orbit and normalization argument of [IndexedReadout](IndexedReadout.lean). The marked shares force the root value one. Reading the tail and summing gives a path through $P(x,\cdot)$. This necessity argument uses no knowledge of how the word set was selected.

## 4. Keeping exactly the same exterior words

This is the uniformity argument. The geometric reduction uses a fixed finite family of base labels and a variable number of input slots. Outside the window of radius $n_e$ all slots agree with the same neutral slot when $e$ is sufficiently large. A compressed exterior word consists of the base word and one neutral slot word. Its alphabet is finite and independent of $e$. Let $b$ be the number of base labels. The threshold in the present construction is fixed at zero because every layer runs the pair checks and every cell is live.

We need two locality bounds.

* Inside the window, [CrossReadout](CrossReadout.lean) bounds every relevant board position by $4(n_e+2)+3$. Both addressed letter indices are at most this number. On the requested layer the entire visible prefix is consequently known from the two flags and blank records.
* Outside the window, turning the finite signal on or off leaves the word unchanged when the arrays of records are fixed. Indeed any changed cell has index $r$ with $e\le r\le H_e$. Take $e$ larger than every fixed multiplier in the board. If changing that cell affected a colour test, a projected tangent at $r$ would be decisive. The capture estimate would put the point in the window of radius $r^2(2(r+1)^2+2)\le n_e$. This proves the claim even at a point on a boundary.

A background consists of canonical arrays for all layers with positive access from every information set, uniformly along primitive recursive addresses. The all-zero background exists. Replacing any one row by another canonical row available without an oracle preserves the background property. In particular, the repair in Section 2 with the zero solution is permitted.

A history records a background, a bound on the rows that have been fixed, and a lower bound for the exterior window. Extensions keep all fixed rows and may increase both bounds. A compressed word is reachable if it can be witnessed outside the current or a larger window after an extension. Each witness depends on at most $b$ rows because each base label at a point needs at most one cell by [SingleCell](SingleCell.lean).

Apply [RowAvoidance](RowAvoidance.lean). First restrict to a history above which the finite reachable alphabet stays fixed. For each word intersect the row supports of all its possible future witnesses. This set grows under extension. Its size is at most $b$. Choose a history maximizing the size of the union of these intersections over all remaining words. No extension can increase that union. Hence every sufficiently large row $e$ can be avoided by a future witness for each word, even after additional rows have been fixed. All these choices are made once for the whole family.

Call the resulting history $p$ and the reachable alphabet $A_0$. For a requested row $e$ first preserve the background of $p$ through row $4(n_e+2)+3$ and require witnesses beyond the window of radius $n_e$. Select the finitely many witnesses in succession. After selecting one, lock all its supporting rows. Its point need only remain outside the fixed window of radius $n_e$ while later witnesses may be chosen still farther out. The resulting background $q$ has witnesses for all of $A_0$ avoiding $e$.

Replace row $e$ of $q$ by a canonical encoding of any desired path and activate its finite signal. The chosen witnesses persist. To exclude additional words, take an arbitrary exterior point. After removing the signal at this point, its word depends on at most $b$ board positions. Each position reads at most two letters. Each letter uses at most two records, one for the root check and one for the delayed data. Thus at most $4b$ records of layer $e$ have to be preserved. For $e\ge12b$ the repair inequality holds. Replace this row by a computable canonical row for the zero solution preserving those records. This background still extends $p$ because $e$ is above its locked rows. Its word is reachable from $p$, hence was already in $A_0$. This argument can use a different replacement for each point. The activated realization itself is fixed.

This proves exact equality of exterior word sets in [ExteriorRows](ExteriorRows.lean). It is here that a bound independent of the number of input slots is essential.

## 5. Computing the output and proving sufficiency

Choose a fixed padding parameter $M$ large enough for the stabilization bounds, the locked rows, the record budget and all multipliers. For input $x$ take $e=\langle x,M\rangle$. Pairing dominates its second projection. All required inequalities now hold uniformly, including the bound on the input slots.

Compute the interior with the original background of $p$, using the known header and blank records on the requested row. Membership of a proposed exact word is an existential real test over the clipped three-dimensional chart. The fixed roof makes the extra threshold parameter unnecessary. The [arithmetic test](OrdinaryComplete.lean) decides this formula by leaving its first real variable unused. The finite exterior table $A_0$ is expanded by repeating the neutral slot. Take the union of these two sets and serialize it. Invalid tables receive a fixed rejected instance. [ComputedTable](ComputedTable.lean) proves total computability without testing whether a path exists.

If an oracle computes a path, the activated drawing in Section 4 has precisely this table. The interior agrees by the prefix bound, and the exterior agrees by both inclusions proved above. Its tagged balls are enumerable relative to the oracle by [RelativeSerialize](RelativeSerialize.lean). Projection provides every higher dimension. For the converse, Section 3 recovers a path and the geometric obstructions force dimension at least three.

To include ordinary realization even for empty classes, take an oracle computing a binary diagonally nonrecursive function. Such a function exists by choosing at each index the opposite bit when the diagonal computation returns zero, and zero otherwise. By [OracleThreshold](OracleThreshold.lean) this oracle can present every ordinarily realizable code in its given dimension. Hence an ordinary realization already implies a path exists. Conversely any path serves as its own oracle. Finally take the zero oracle for effective recognition. [UniformSpectrum](UniformSpectrum.lean) combines the arguments.

The conclusion is existence of one computable function in Mathlib's sense. A finite stabilized alphabet, a computable background and a padding bound are fixed by existence proofs before the input is known. This distribution does not extract their numerical values or provide a runnable generator for explicit examples. No uniform functional converting every name of a realization into a path is asserted.

## 6. Why even the full space needs unbounded output size

Here the quantifier is over **all** computable selectors with the weaker specification of Theorem 3. Let $H(i)$ say program $i$ halts at zero. Uniformly in $i$, forbid a string of length $n+1$ exactly when $H(i)$ holds and program $n$ at input $n$ halts with output equal to the final bit of the string. Never forbid the empty string. Both halting conditions have finite witnesses. This yields a uniformly co-c.e. family of allowed strings, so the primitive recursive index substitution in Section 1 applies.

Every class in this family is nonempty by binary diagonal avoidance. If $H(i)$ fails, no string is forbidden and the constant zero sequence is a path. If $H(i)$ holds, no computable sequence can be a path. A program computing such a sequence would contradict its own bit at its index.

Suppose the selector used at most $N$ labels on every index forbidding no strings. On the constructed family the conjunction
$$
 \text{at most }N\text{ labels}\quad\land\quad
 \text{effective realization exists in dimension three}
$$
would be equivalent to failure of $H(i)$. For each fixed $N$ this conjunction is decidable. There are finitely many semantic codes on at most $N$ labels. Membership of a word in the normalized input is primitive recursive even with repetitions and invalid entries. A finite truth table therefore suffices, without any uniform procedure to find these truth tables as $N$ varies. The contradiction proves Theorem 3. The formal proof in [SpectrumOrder](SpectrumOrder.lean) includes the bounded-label decision lemma.

## 7. Verification and provenance

The [joint audit](ReviewUniform.log) gives the Lean definitions, theorem types and axiom reports. The [proof distribution](README.md) records the compiler, dependency pin and reproduction instructions. The geometric, real-arithmetic and fixed-class arguments are supplied by the [preceding release](https://github.com/holy-liu/open-convex-codes/tree/0d8cea15577522266883721bbe50937c3428b4c8/RealDecision). This draft concerns open convex sets with the empty word convention in Section 1. The English exposition and its correspondence to the formalization remain subject to review.

