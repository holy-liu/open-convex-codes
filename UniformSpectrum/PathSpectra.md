# Realization spectra of effectively closed classes

> Earlier manuscript. See the [uniform index theorem](Uniformity.md) for the resolution of the uniformity question. Links to the joint audit have been updated.


**Companion research manuscript · December 2026 · Developed with OpenAI Codex**

## 1. A representation theorem

Let $P\subseteq 2^{<\mathbb N}$ have computably enumerable complement and write
$$
 [P]=\{g\in 2^{\mathbb N}:\forall n,\ g\!\upharpoonright\!n\in P\}.
$$
It is immaterial whether $P$ itself is closed under taking prefixes. This describes exactly the effectively closed classes of binary sequences. Let $E^Y_d(p)$ mean that one partial program relative to the total oracle $Y:\mathbb N\to\mathbb N$ supplies the tagged rational balls of an open convex realization. The dimension and incidence conventions are those of the [recognition paper](Recognition.md).

**Theorem A.** If $[P]\ne\varnothing$, there is one finite code $p$ such that, simultaneously for all $Y$ and all $d$,
$$
 E^Y_d(p)\quad\Longleftrightarrow\quad
 d\ge3\ \land\ \exists g\in[P]\ (g\le_T Y).
$$
Ordinary realizations exist in precisely the dimensions $d\ge3$. Every realization has the two geometric obstructions described in Section 6 of the recognition paper. The theorem is [NeuralCode.path_spectrum](PathSpectrum.lean).

The quantifier order matters. One code works across every oracle. The proof chooses that code from finitely many possible incidence sets. It does not give a computable selector that takes arbitrary indices for $P$ as inputs. Both directions concern existence relative to a given oracle. They do not require a single functional translating all names of models to names of paths.

**Why choosing a maximal image does not suffice on its own.** A witness for every word might prescribe a finite prefix of the path. Two oracles might be able to compute paths only in incompatible subtrees. We will protect finitely many local observations while replacing the path by *any* other path. The cost per protected observation is bounded independently of the number of bits used to represent a variable. That independence lets us choose the size of the representation after the geometric alphabet has been fixed.

## 2. Positive information

For a predicate $A$ on natural numbers, say $D$ is positively enumerable from $A$ if membership has finite positive certificates. A certificate consists of a natural bound and a list of elements of $A$. A primitive recursive test on the proposed input and certificate accepts at least one valid certificate precisely for the members of $D$. The definition by eventual positive evidence in [PositiveInfo](PositiveInfo.lean) is equivalent to this formulation by [Pos.certificates](PositiveClosure.lean).

Call a finite-valued sequence *available* if each of its fibres is positively enumerable. Availability is preserved by finite products, fixed finite maps, primitive recursive indexing and finite modifications. The last property allows a proof to retain a finite table from a previous choice of solution. See [FinitePalette](FinitePalette.lean) and [PaletteOps](PaletteOps.lean).

The stronger statement [PathCodes.closed_class](ClosedClass.lean) uses positive enumeration of balls from arbitrary $A$ on one side and availability of a branch on the other. Substitute the graph of $Y$ encoded by natural pairing for $A$. Finite queries to a total function give finite positive graph evidence. Conversely a graph computation can search initial segments of that graph. The formal proofs handle the partial recursive constructors and divergent computations in [GraphEvidence](GraphEvidence.lean), [OraclePrefixes](OraclePrefixes.lean) and [GraphCriterion](GraphCriterion.lean). [OracleModels](OracleModels.lean) assembles the finitely many label enumerations into a single tagged program. The Boolean fibre test is identified with Turing reducibility in [PathSpectrum](PathSpectrum.lean).

## 3. A binary tree as quadratic equations

Work over $\mathbb F_2$. Use a variable $x_0$ for zero and a variable $x_s$ for every finite binary string, with separate, primitive recursively assigned indices. Require
$$
 x_0=0,\qquad x_\varnothing=1,\qquad
 x_{s0}x_{s1}=0,\qquad x_{s0}+x_{s1}=x_s .
$$
Whenever the enumeration forbids $s$, require $x_s=0$. There is a primitive recursive sequence of equations
$$
 x_a x_b + x_u+x_v+c=0,\qquad c\in\mathbb F_2.
$$
For instance $x_0^2+x_0+x_0=0$ forces zero. The sum equation uses the root as a multiplicative unit. A forbidden-node equation is switched on by finite evidence at the given stage. Repetitions are harmless.

The characteristic sequence of the prefixes of any branch satisfies the equations. Conversely a marked node has exactly one marked child. Following that child recursively from the root gives a branch. The two constructions preserve availability. In the forward direction each finite prefix is tested by finitely many Boolean queries. In the reverse direction a finite computation history is checked by comparisons at the preceding prefixes. See [BinaryPaths](BinaryPaths.lean), [TreeVectors](TreeVectors.lean) and [TreeEquations](TreeEquations.lean).

## 4. Bounded observations can be preserved

This is the algebraic step. Fix a positive side length $m$ and write $B=m^2$. Represent each variable by
$$
 x_n=\sum_{i<m} X(n,i).
$$
In equation $e$ the indices $a,b,u,v$ and the bit $c$ depend on $e$. Write $t=i+mj$ with $0\le i,j<m$. Define
$$
 w(e,t)=X(a,i)X(b,j)
   +[j=0]\big(X(u,i)+X(v,i)+[i=0]c\big).
$$
Summing over the square gives exactly the left side of equation $e$. For a table $H$ define
$$
 D_H(e,t,l)=\sum_{z<l}\left(H(e,t,z)-H(e,z,t)\right).
$$
Require $D_H(e,t,B)=w(e,t)$ for all $t<B$. Summing cancels every edge with its reverse. Conversely for a solution and any initial $H$, choose one vertex $h<B$ and put
$$
 H'(e,t,z)=H(e,t,z)+[z=h]\left(w(e,t)-D_H(e,t,B)\right).
$$
The discrepancies have sum zero. The outgoing correction gives the required discrepancy at every vertex and the incoming correction at $h$ sums to zero. See [SquareBalance](SquareBalance.lean).

### A finite alphabet independent of the side length

A record at address $(e,t,l)$ consists of nine field elements. They are the raw value $X(e,t)$, the four variable readings for $w(e,t)$, the two directed edge values, and the current and next partial sums. Unused fields at the end and records out of range have canonical zero conventions. The address is encoded by two natural pairings. Pair comparisons perform the following checks.

1. Equal addresses agree. Each variable reading agrees with the raw field at its referenced address.
2. The reversed edge agrees with the forward field at the transposed address.
3. The initial partial sum vanishes. The successor adds the outgoing value and subtracts the incoming value. Its reported result agrees with the next record.
4. The final partial sum is the local weight.

These tests are primitive recursive for each pair of letters, uniformly in $m$ and the two addresses. [SquareRecords](SquareRecords.lean) verifies the canonical records. [SquareDecode](SquareDecode.lean) recovers a solution even from noncanonical valid records. [SquareTests](SquareTests.lean) verifies the computation bound.

### The repair lemma

Suppose $s$ records of a canonical solution are to be kept and $3s<m$. At each protected address avoid the three indices $t,t\bmod m,\lfloor t/m\rfloor$. Take $r<m$ outside their union and set $h=r+mr$. The protected vertices are different from $h$.

Fix any desired solution $x'$. Keep the old rows of $X$ for the protected equation numbers and the variables they reference. Start with zero elsewhere. Add the discrepancy between $x'_n$ and the current row sum to column $r$ of each row. This leaves all protected raw and variable fields unchanged. In particular the weight at every protected vertex is unchanged.

Keep the old edge tables of the finitely many protected equations and start with zero elsewhere. Apply the correction above using the new weights. A protected vertex has zero discrepancy, so none of its outgoing edges changes. It is different from $h$, so no incoming edge changes either. All its partial sums are preserved at once, even when a sum includes many unobserved edges. Hence the complete protected records are unchanged.

For availability, $m$ is fixed. Only finitely many column and edge coordinates per retained row are used in the records. At a fixed coordinate the retained part differs from zero on finitely many equation or variable indices. Every correction then uses finite sums and products, available solution values and primitive recursive access. The original infinite solution is not needed as an oracle. This is [SquareRepair](SquareRepair.lean) and [System.flexible](SquareAccess.lean).

## 5. Realization of pair constraints

Let a fixed finite alphabet have a primitive recursive pair condition $K(e,j,t,a,b)$, with equality forced on the diagonal. A valid sequence $v$ in layer $e$ has $K(e,j,t,v_j,v_t)$ for all $j,t$. Use the preceding record system with $m=e+1$. The alphabet and the tests for all layers are chosen once.

Choose distinct primes $p_0,p_1,p_2,\ldots$ as in `GridCode.Tape.factor`. A position is addressed by their exponents. The first three record the layer $e$ and the two sequence indices $j,t$. For each forbidden pair take a finite track detecting violations. The extra coordinates needed by these tracks are finite in number. The device is described in [PairBoard](PairBoard.lean).

A seed begins on the first axis. At an inactive seed it must propagate to the next layer. The tail condition forbids arbitrarily late inactive seeds, so some layer is active at its origin. Activity propagates in both record directions. One stored letter is constant along the third coordinate, the other along the second. Diagonal agreement identifies the two sequences, and the trackers enforce the pair condition on their common values. Conversely a valid sequence gives a full run with that layer active. The finite initial exceptions are below the cutoff $p_0^e+1$. The proofs are in [PairDecode](PairDecode.lean) and [PairReadings](PairReadings.lean).

The calibrated projective chart reads the selected layer on a sequence of addresses $p_0^e p_1^j$. The finite sign argument of the recognition paper works with positive information. A common unknown positive scale cancels. The finitely many membership tests for colour labels yield the fibres of the sequence. This proves necessity for arbitrary realizations. Conversely positive access to the records suffices to enumerate every required open region of the drawing. Each ball test needs a finite colour prefix and a real decision procedure on finite input. See [PairOrbit](PairOrbit.lean), [RelativePanels](RelativePanels.lean), [RelativeSerialize](RelativeSerialize.lean) and [PairTransfer](PairTransfer.lean).

The alternating marker is independent of the chosen solution. The first layer has the marker along the progression with addresses $p_2^t$ and the next lacks it along $p_0 p_2^t$. [PairGeometry](PairGeometry.lean) derives both the analytic and the component obstructions from these two rows.

## 6. Why one exact code suffices

The key geometric fact is stronger than continuity at each point. Each label at each point needs at most one board cell, independently of the layer. In the normalized colour region the carrier inequalities are
$$
 y>(2n+1)x-n(n+1)-1/100
$$
and a potentially decisive raised tangent at $n\ge1$ satisfies
$$
 y\le 2nx-n^2+1/10 .
$$
If two such tangents at $n<q$ were decisive, the chord at $n$ would give $x<n+11/100$ and that at $q-1$ would give $x>q-11/100$. These are incompatible. Once the projection, scale and shift are fixed, the same estimate applies to the corresponding label. The auxiliary sign and slot labels do not require record values. See [SingleCell](SingleCell.lean).

Let $b$ be the number of base labels and $w$ the size of the entire potential word alphabet for the fixed template with one slot. Both are independent of $m$. Choose $m>6bw$. Among canonical runs at this size select one whose exact word set is maximal for inclusion. There is such a run because the class has a path. For each occurring word retain a single witness point. At most $bw$ board cells suffice for all witnesses. Each cell reads at most two records. Thus $s\le2bw$ and $3s<m$.

Now start with any available path and apply the repair lemma. Every old word survives at its chosen point. The repaired run is also canonical, so maximality rules out extra words anywhere. It has exactly the same word set, including the words occurring only on boundaries. Serializing this set is legal because there is an actual drawing. Projection from higher dimensions preserves the word set. In the other direction any realization supplies a valid sequence in some layer and hence a solution, regardless of how the selected maximal image was obtained.

[BoundedImage](BoundedImage.lean) proves the counting and maximality lemma. [RepairRepresentation](RepairRepresentation.lean) combines it with the drawing and decoding procedures. [ClosedClass](ClosedClass.lean) applies the general result to the square, finishing the proof of Theorem A.

## 7. A single maximal requirement

**Theorem B** ([OracleThreshold](OracleThreshold.lean)). There is a fixed finite code $u$ with the geometric promise and no effective realization in any dimension such that
$$
 E^Y_d(u)\iff d\ge3\ \land\ Y\text{ computes a binary diagonally nonrecursive function}.
$$
Equivalently, $Y$ can supply a model of $u$ in some dimension precisely when it can supply a model of *every* ordinarily realizable finite code in its given dimension. The last condition means a presentation exists separately for each instance. It does not assert an algorithm for selecting one from the instance.

The lower bound uses a universal partial binary prescription on program-input pairs. A presentation recovers a total extension from a live row. The diagonal restriction and a compiler sending an input to a program that simulates its designated computation give the equivalence with binary diagonal avoidance. The diagonal function cannot itself be computable. See [UniversalInstance](UniversalInstance.lean) and [BinaryDNR](BinaryDNR.lean).

For sufficiency, fix the dimension, the code and valid integer bounds on the ordinary compactness data. Query the normalized functions at rational centres against positive rational thresholds. Either weak inequality may be chosen at equality. Finite strings of answers are tested by rounded tables with the mesh error and Lipschitz allowance. Unsatisfiability is computably enumerable because a failed finite resolution refutes a string, and tables at every resolution yield a limiting realization with the prescribed answers. At any feasible node at least one child is feasible. A universal binary extension separates the competing searches for failed children, thereby producing an available branch through the feasible histories. The weak threshold answers suffice to enumerate a covering family of open balls.

The formal links are [ThresholdTest](ThresholdTest.lean), [CoherentChoice](CoherentChoice.lean), [ThresholdOpen](ThresholdOpen.lean) and [UniversalModel](UniversalModel.lean). The case of a computable oracle is identified with effective recognition in the same package.

## 8. Remaining uniformity question

Theorem A fixes a single class before choosing the maximal image. For a computable family of classes one could ask for a computable map from the family parameter to a code that works for every oracle. The classification in the recognition paper already gives uniform reductions for the two yes/no recognition tests. It does not settle this stronger demand about all oracles at once.

The separate lemma [RowAvoidance](RowAvoidance.lean) concerns a possible next step. For a finite alphabet, stabilize the reachable set in a cone of extensions. For each remaining word, intersect the supports of all possible future witnesses. The intersection grows under extension and has cardinality bounded by that of one witness. The union over words therefore has a finite maximum size. After attaining this maximum one can avoid any sufficiently large row in a witness for each word. If each chosen witness can be preserved under further extension, finite induction realizes them all at once. This lemma has no hypothesis about neural codes. A uniform geometric reduction would still have to realize the support and preservation assumptions and compute the requested output.

