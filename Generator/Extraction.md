# A finite observation principle for open convex code spectra

Research note · 29 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

## 1. Question

The [uniform index theorem](https://github.com/holy-liu/open-convex-codes/blob/5b90ad742dc4c87d3f41bd1b5692d066afe6d804/UniformSpectrum/Uniformity.md) fixes one computable function mapping an index of forbidden binary strings to an exact finite code. Realization by open convex sets in dimension $d$ is equivalent to $d\ge3$ and the existence of an infinite path. A presentation relative to $Y$ exists precisely when $d\ge3$ and $Y$ computes a path. The proof chooses a background of infinitely many dormant rows, a common exterior alphabet and a threshold by stabilization. Can we eliminate these choices from the calculation?

We give a zero-background construction in which the remaining choice is an inclusion-maximal exterior for the particular input. We then separate the search for an exterior from the existence of any path. This yields an increasing sequence of exterior tables with a uniform bound on the number of strict changes. We have no effective bound on the stage of the last change.

Use the board, the activated row, the finite interior calculation and the chart of the uniform index theorem. Let $b$ count the base labels. Write $w$ for the cardinality of the set of all possible compressed exterior words, including patterns that may never occur. These numbers depend on the fixed device. Use
$$
M=6wb+1,\qquad e=\operatorname{pair}(i,M),\qquad m=e+1 .
$$
Here the pairing is Mathlib's square pairing. It dominates each argument. The program is the first projection of $e$. The chart still uses the old radius $n_e$. The inequality for the slots follows from $p_0\le p_0^e\le p_0^ep_1^e$ for positive $e$. We do not need the largest multiplier to clear an exterior seed. We retain the actual seed when testing the compressed exterior. Every row except $e$ is the blank array, which is legal for the gated system. The interior sees only the header of the active row.

## 2. Repair with the entire header frozen

For the quadratic system $Q_e$ over $\mathbb F_2$, each variable has $m$ shares. The active header requires all root shares in the order $1,0,\ldots,0$. Each letter has two flags and a possibly delayed record. For a finite set $V$ of letter addresses, take the image under subtraction of the delay, with subtraction truncated at zero. A record has address $(a,t,l)$ consisting of a block, a vertex and an edge or partial sum index. Exclude from consideration the three column indices $t,t\bmod m,\lfloor t/m\rfloor$ of each such record. When $3|V|\le e$ a spare column $r<m$ remains.

Always retain the root block together with the sampled blocks and their input variables. Correct the shares in column $r$ to sum to any prescribed solution having root one. The root shares already sum to one, so their correction vanishes. Thus every header position survives, at no charge to the observation budget. The correction to the edges uses the hub $r+mr$. At each protected vertex the local contributions are unchanged. The outgoing correction is zero if the balance equation holds at that vertex, and the incoming edges are unchanged because the protected vertex is not the hub. Both partial sums in the record survive. These facts are proved in [FrozenRoot](FrozenRoot.lean) and [LocalCertificate](LocalCertificate.lean).

For an existing activated run, choose one witness point per compressed word. A point uses at most $b$ cell readings and each cell accesses at most two letters on the active row. Hence the union of addresses has size at most $2bw$. The repair applies simultaneously. Starting from an inclusion-maximal exterior, the repaired run cannot add another word. It therefore realizes exactly the same table with the information available from any prescribed path. This gives the finite family in [ZeroMenu](ZeroMenu.lean). Every candidate is sound by geometric readout. For each input at least one of the $2^w$ options is complete for all oracles and dimensions simultaneously. This statement alone would still leave the correct option dependent on an unknown activated run.

## 3. Eliminating the path from the table test

Consider an arbitrary proposed set $W$ of compressed words. Guess one real point outside the window for each word. The addresses needed at those points admit explicit formulas. In the normalized coordinates of any colour test the carrier inequalities are
$$
 x>1/2,\qquad y>(2n+1)x-n(n+1)-1/100\qquad(n\in\mathbb N).
$$
The largest right side occurs at $\lfloor x\rfloor$. If a tangent at a positive integer $n$ can affect the colour, then $y\le 2nx-n^2+1/10$. Combining this inequality with the chord inequalities at $n-1$ and $n$ gives $n-11/100<x<n+11/100$. Hence the only relevant address is $\lfloor x+1/2\rfloor$. The result is valid at ties and at boundary points. The formulas are applied after each label's coordinate rescaling.

Read the two letter addresses at each selected board cell. Guess their values on the union $V$ of these addresses. The local certificate uses finite arrays of shares and edges indexed by the sampled blocks, the root and their coefficient inputs as needed. The share and edge coordinate indices are less than $m^2$. Check the header quota, the balance equation only at touched in-range vertices, and the values of the requested letters. Apply the chart to the trial data, filling unused letters with a fixed default. The nearest-integer formula makes this default irrelevant. The test does not quantify over a legal infinite run.

Every actual exterior passes the test by restriction. Conversely, given a solution of the activated equations, the local repair extends a passing certificate to a genuine run containing every requested word. Thus an inclusion-maximal passing set is exact whenever a solution is available. The empty set always passes. If no solution exists the readout excludes all models, regardless of the selected table. See [ExteriorCertificate](ExteriorCertificate.lean), especially the two directions of the test and its maximality lemma.

## 4. Increasing tables and their limit

At stage $N$ restrict the sampled cell addresses to at most $N$. Start with an inclusion-maximal passing table and extend it at the next stage to an inclusion-maximal passing superset. Each test persists. Each strict update adds at least one word. Therefore at most $w$ updates occur. Every unconstrained passing table has finitely many witness points, each with a finite list of addresses. Taking a maximum over the finitely many passing tables shows that the bounded test eventually agrees with the unrestricted test on every table. From then on the selected table is constant. The proof in [IncreasingTables](IncreasingTables.lean) gives the full spectrum at the limit for every increasing choice of maximal stage tables. At earlier stages it gives the necessary condition for every oracle presentation.

This is a classical sequence theorem. It does not implement the bounded geometric test as a program. A bound on the number of changes gives no rule for knowing that the current table will never grow. The formula for $M$ takes the actual device cardinalities as inputs. We have not numerically constructed the universal device, chart or interior calculation. The earlier existence proof continues to apply.

## 5. A limit on black-box extraction

For an arbitrary program $i$ consider the single possible word and a history $q\in\mathbb N$. Permit a witness with support $\{t\}$ precisely when $t\le q$ and $t$ is the first successful bounded simulation of $i$ at zero. This is a primitive recursive test of the stage and the singleton index. A witness persists at all later histories. The word is reachable from any history exactly in the halting case. In that case any valid row-avoidance threshold must be at least $t$, because no witness avoids $t$. A uniform computable procedure for the threshold would decide halting by simulation through that threshold. The same obstruction applies to the reachable alphabet itself. [RowBarrier](RowBarrier.lean) formalizes both conclusions.

This argument concerns all observation systems of this kind taken together. It gives no impossibility theorem for the particular fixed board of the uniform index theorem.

## 6. Executable results

For safety automata, repeated deletion of vertices without a surviving successor computes the viable states after at most the number of states in the input. Choosing a viable successor gives a primitive recursive path from every viable state. In this case the full spectrum reduces to nonemptiness and the dimension condition. The positive code comprises all proper subsets of four labels. In three dimensions use positivity of $x,y,z,-x-y-z$. Helly's theorem rules out dimensions below three. Projection works in higher dimensions. The negative code forces a nonempty convex set to be covered by two disjoint open pieces both meeting it. [ExecutableCodes](ExecutableCodes.lean) and [SafetyGraph](SafetyGraph.lean) verify the codes and the reduction.

For arbitrary programs the separate stage command searches strings of length $t$, testing all prefixes for $t$ steps. A string that fails can never pass at a later stage. Compactness of binary sequence space gives the converse at the limit. The program returns one of the same two codes and changes at most once. All stages pass for an inhabited class of binary diagonal avoiders even though it has no computable branch. [StageSearch](StageSearch.lean) proves this limitation. This stage command does not implement the exterior sequence of Section 4.

The runtime also computes the padding formula and expands supplied finite compressed words. [RuntimeProof](RuntimeProof.lean) proves exact correspondence for the graph and program commands, validates early termination at long encoded prefixes, and verifies the slot expansion using the original label numbering. See the [run instructions](README.md) for the inputs and the verification boundary.

