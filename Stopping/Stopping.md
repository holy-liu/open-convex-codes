# Stopping times for exterior tables of open convex neural codes

Research note · 29 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

## Abstract

We study the extraction step in the [finite observation construction](https://github.com/holy-liu/open-convex-codes/tree/55e48c3b979ae2c2e9755c89fe791312fa6f55c5/Generator). We construct a fixed finite refinement of a universal board for which a computable bound on the last change would decide halting, even on presentations of one fixed nonempty closed class. The obstruction survives serialization of the complete geometric image. A second refinement reads exclusion of a specified infinite sequence. For that refinement even an arbitrary reindexing preserving two point-membership questions cannot give a computable selector of the specified images.

We also give recodings that remove these particular obstacles. A single translation preserves ordinary nonemptiness and the entire oracle spectrum while excluding every point of a given uniformly computable sequence. For the point with index $j$ a finite rejection witness appears by a computable time depending on the input and $j$. These results distinguish tests that can be settled effectively from the outstanding problem of selecting all the words in the exterior table.

## 1. The scope of the lower bounds

Let $P_i(L)$ mean that machine $i$ does not halt on the natural number encoding the finite binary string $L$. Write
$$
X_i=\{g\in 2^{\mathbb N}:\forall n\ P_i(g\upharpoonright n)\}.
$$
We use the [uniform spectrum theorem](https://github.com/holy-liu/open-convex-codes/tree/5b90ad742dc4c87d3f41bd1b5692d066afe6d804/UniformSpectrum) and its later zero-background variant as the starting point. In the latter construction the row number $e>0$ has first unpairing coordinate $i$. The header of row $e$ activates a solution of the path equations. Every other row carries the zero array. A fixed rational chart maps a three-dimensional parameter space into the model.

For any live choice $C$ on the active row, write $W(C)$ for the compressed words outside the prescribed box. The finite observation theorem gives a relaxed test $A_e(W)$ and tests $B_{e,N}(W)$ that restrict all sampled integer addresses to at most $N$. For each fixed $e$ the predicates $B_{e,N}$ eventually agree with $A_e$ on all tables simultaneously. When a solution is available and $e$ meets the observation budget, every inclusion-maximal $A_e$-table equals $W(C)$ for some $C$. A chain of inclusion-maximal stage tables can be chosen increasing. Its number of changes is bounded by the cardinality of the finite word alphabet.

Here a **generated image** means exactly the serialized joint image obtained with this zero background, this board and chart, some positive row with the specified first coordinate, and some live choice $C$. The padding and $C$ may depend arbitrarily on the input. The lower bounds below concern generated images for two explicitly refined boards. They place no restriction on a code with the desired realization spectrum produced by a different method. In particular the earlier existence theorem for a computable reduction is unaffected.

## 2. How one can read a color from a word

Fix a predicate $P$ on the finite set of cell colors. A word passes the readout test if some base color label $t$ with $P(t)$ is present and some base color label $z$ is absent. The two labels use the same projection. This condition excludes the region in which all colors occur.

In the model, the color field is a carrier together with strict tangent inequalities at the positive integers for colors other than the one displayed. At an admissible point with normalized abscissa $x$, the only integer that can matter is $\lfloor x+1/2\rfloor$. If the readout succeeds, the inequality for the absent label fails there, while the one for the present label forces the cell color to equal $t$. That integer belongs to the finite set of addresses used in the stage test. Conversely, at normalized coordinates $(m,m^2)$, $m\ge 1$, exactly the label of cell $m$ is present among the base colors. The argument includes the width correction of the original model. See [ExteriorRead](ExteriorRead.lean).

These samples occur arbitrarily far outside the box in a legitimate rational chart. When choosing the generic directions, add the coordinates $X,Y,W$ to the auxiliary list of linear tests. The original calibration still holds, and the projection of the affine plane onto these three coordinates is onto. Choose the rational clipping parameter $R$ positive and above the sign-pattern cutoff. For $m>n$ take a parameter with projected coordinates $(m,m^2,1)$ and scale the parameter by a sufficiently small $c>0$. At the origin $X=Y=W=0$ and $Z=1$. The new point has coordinates $(cm,cm^2,c)$ in the three projections, passes the clipping condition and satisfies $Z>2X$. The base projection and the shifts in $X$ and $Y$ violate the upper box constraint on $X/W$. The remaining shift has $W+Z>2X$. Hence the point lies outside the entire four-projection box of radius $n$. This simultaneous construction is proved in [VisitingChart](VisitingChart.lean).

## 3. An obstruction on presentations of a single closed class

**Theorem 1.** There is a fixed universal board with a prepared rational chart such that on the promise $X_i=\{g:g(0)=0\}$ the following conclusions hold.

1. Every input has a generated image. No total computable function returns a generated image for every promised input.
2. There is no computable choice of a maximal relaxed table in any fixed finite effective encoding.
3. There is no total computable bound $N(i)$ by which even one maximal relaxed table passes the bounded test at the standard padded row. For each proposed computable bound some promised input forces every increasing chain of maximal stage tables to change after that bound.

**Proof.** Let $H(i,t)$ be the bounded simulation of machine $i$ on the encoding of the string $11$, with a positive result when a halt has been seen by time $t$. For a tape point $x$ adjoin to the finite probe state the bit
$$
[x_1=0]\ \land\ H(\pi_1(x_0),x_2),
$$
where $\pi_1$ denotes the first coordinate of the unpairing map. The original conflict test uses the first projection of the new probe. Projection also proves the copy condition. The new bit is primitive recursive and unaffected by increments beyond the first three axes. This changes the observable colors, while the old pair constraints and their valid lines remain unchanged.

Read the conjunction of this bit with the second header flag of the left letter. When $x_1=0$, that flag holds on the active row because the first root share equals one. It fails on every blank row. Hence the conjunction occurs exactly when
$$
x_0=e,\quad x_1=0,\quad H(\pi_1(e),x_2).
$$
The integers $p_2^t p_0^e$ have tape coordinates $(e,0,t)$, with $p_j$ the corresponding prime. Once a halt occurs there are arbitrarily large such cells. There is always a color failing the conjunction, for instance the cell at address one. Section 2 now gives a finite test on $W(C)$ equivalent to rejection of $11$, independently of $C$. See [WatchedBoard](WatchedBoard.lean).

For the bounded test one need not complete the local certificate. On any trial run an observed positive flag still forces the active row, since the blank rows have the wrong root share. The responsible cell $m$ satisfies $x_2\le m\le N$. Therefore a bounded table with a positive readout certifies that the simulation has halted by time $N$.

Using primitive recursive specialization, from $a$ obtain a program forbidding $1$ always and $11$ precisely if machine $a$ halts on input zero. Every resulting class is exactly the promised cylinder. Its all-zero branch supplies a solution. By the maximal-table theorem, the readout from any maximal relaxed table decides the halting question. If a proposed bound suffices for even one such table per input, the bounded simulation itself gives the same decision. An increasing stage chain constant from that bound on would supply exactly such a table by eventual equality of the predicates. See [ConstantClass](ConstantClass.lean).

For the output claim, every live row supplies an actual drawing, so the validity check in the serializer takes its positive branch. Every joint word is represented by a list, and every listed word comes from the joint image. The test of presence and absence of the two base labels is primitive recursive on that list. Any positive reading, including one in the interior, implies the simulated halt. A halt guarantees a reading in the exterior. Thus it suffices to scan the output alone, even when its padding and the selected row contents are unknown. The existence and impossibility statements are combined in `UniformCodes.Trace.fixed_example` in [FixedObstruction](FixedObstruction.lean). $\square$

## 4. A decidable tree and a second obstruction

For input $i$ and delay $K$ we accept a list $L$ when $|L|\le K$, or when every prefix of $L$ has passed a simulation of $|L|$ steps. This is the executable predicate `DelayedTree.node`. The accepted lists form a primitive recursive prefix-closed tree. If a prefix of length $n$ is rejected at time $t$, the proposed path fails at depth $\max(n,t,K+1)$. A genuine path passes at every depth. Thus every individual path is preserved, and we have primitive recursive specialization to an index for the complement of the new tree.

Every finite list of exact string queries has a computable common cutoff in the new presentation. For each query the node test decides acceptance. For a rejected node one searches until the specialized program registers its rejection. The search for a common stage terminates because the list is finite. With $K\ge2$ the direct query about $11$ is silent on every attainable table of the first board.

A second fixed refinement replaces the bounded simulation in Section 3 by
$$
H_*(i,t) \iff \exists n\le t\ \text{the program rejects }1^n\text{ by time }t .
$$
This test is primitive recursive, persists after success, and eventually succeeds exactly when $1^\infty\notin X_i$. The same flag and geometric observations apply. They use the same finite alphabet and label scan, with different scan values on the tape.

**Theorem 2.** Suppose a reindexing $r$ sends each class containing $0^\infty$ to a class containing $0^\infty$, and for these inputs preserves whether $1^\infty$ is a member. No computable function of the original input can output a generated image of the second board for $r(i)$ on every such input. This holds even without a computability assumption on $r$. For computable $r$ the corresponding bounded-stage selection has no computable cutoff, even with variable sufficiently large padding.

**Proof.** From $a$ specialize an enumerator forbidding the single prefix $1$ exactly if machine $a$ halts on zero. Every input has the promised all-zero branch. The membership question for $1^\infty$ survives the translation and decides nonhalting. A finite scan of the geometric image decides its negation. For the cutoff version we can compute $r(i)$ and simulate the bounded test $H_*$ there. The previous argument applies to a sufficiently padded maximal table. The hypotheses hold in particular for the delay translation above, even with input-dependent delay. The two results and the precise quantifiers appear in [QueryBoundary](QueryBoundary.lean). $\square$

These examples separate two issues. A redundant rejection in a presentation can be hidden by changing the enumeration. A query about an infinite path survives every translation preserving the entire set of paths.

## 5. Preserving the oracle spectrum

For the intended application we may change the paths themselves if we preserve existence and, for each oracle $Y$, the existence of a $Y$-computable path. The following constructions give explicit maps in both directions on paths.

**Finite family.** Given $m$ points $g_a$ and a short-query bound $K$, take a marker $w$ of length $m+K+1$. Its $a$-th bit for $a<m$ is the complement of $g_a(a)$, with the remaining bits zero. Accept all shorter strings. From the marker length on, require the prefix $w$ and apply the decidable node test with zero delay to the suffix. The new paths are exactly $w$ concatenated with old paths. Adding and deleting the marker preserve computability relative to each oracle. For fixed marker data the index transformation is primitive recursive. The finite point tests each fail by the marker length, and there is a common computable simulation bound for the fixed list.

In particular, for $m=1$, $g_0=1^\infty$ and $K=2$, the marker is $0000$. The first observation never fires. The second fires by a computable time on every input. This gives the formal result `PrefixShift.two_signals` in [PrefixShift](PrefixShift.lean). It settles those two bits only.

**Countable family.** Let $G(j,n)\in\{0,1\}$ be a total computable function of both variables, and fix $K$. Form a new path $h$ from an old path $g$ by
$$
h(2j)=1-G(j,2j), \qquad h(2j+1)=g(j).
$$
On a string $L$ longer than $K$, check the even positions of every complete pair and apply the zero-delay node test to its odd subsequence of length $\lfloor |L|/2\rfloor$. Accept all shorter strings. The complement is uniformly enumerable. For fixed $G,K$ this gives a primitive recursive transformation $r$ of indices.

To recover the constraints at any depth $n$, inspect a transformed path at length $2(n+K+1)$. This forces the prescribed even bit at position $2n$. Heredity of the odd-subsequence test recovers the node of depth $n$. Conversely encoding any genuine old path passes the test. Deleting even positions computes the inverse. In particular
$$
X_{r(i)}\ne\varnothing\iff X_i\ne\varnothing,\qquad
(\exists h\in X_{r(i)}\ \ h\le_T Y)
\iff(\exists g\in X_i\ \ g\le_T Y).
$$
For each $j$, the prefix of $G(j,\cdot)$ of length $2(j+K+1)$ fails at position $2j$. This string can be computed from $j$. Searching for its rejection terminates and gives a total computable time $N(i,j)$. All larger simulation budgets still register that rejection. The proof of `Interleaved.avoid_sequence` is in [Interleaved](Interleaved.lean).

The assumption on the list matters. There is one total algorithm evaluating $G(j,n)$ for every pair. The conclusion does not assert a bound independent of $j$, or a diagonalization against all computable points.

**Why these particular bounds cannot simply be maximized.** For fixed $i$, the displayed witnesses have strictly increasing lengths as $j$ increases. Their natural-number encodings are distinct, since decoding recovers the string. In Mathlib's bounded simulation, a successful evaluation on input $a$ at budget $t$ implies $a<t$ by `Nat.Partrec.Code.evaln_bound`. No single budget can therefore witness rejection on all of these particular inputs. This elementary observation about the chosen witnesses is separate from the formal theorems. Some points may have much shorter rejection witnesses.

## 6. What remains

The geometry can record the occurrence of a color at an unbounded integer address. Even when the final alphabet has bounded size, that occurrence can encode a halting question. The recodings in Section 5 settle particular families of inputs to the detectors. A settled detector bit does not imply that all words involving that bit have appeared. The other colors, the simultaneous pattern of projections and the local certificate still matter.

A sufficient further result would exhibit a particular universal device and a computable procedure to find, on each recoded input, one maximal attainable exterior together with its finite witnesses. Another route could use an image outside the zero-background family. The lower bounds only exclude a proof relying on the abstract finite-probe conditions alone. The earlier uniform spectrum theorem remains an existence result with fixed choices. We do not supply a complete executable compiler to exact neural codes.

## Verification scope

The formal statements use the existing Lean definitions of the tape, record system, chart, relaxed test and list serializer. The first obstruction includes an existential theorem supplying the full geometric setup. The second is stated for the displayed board refinement and any chart satisfying the same hypotheses. Such charts exist by the general visiting-chart lemma. The finite and countable recodings are proved separately from the geometry. The dependency archive, proof logs, finite checks and reproduction procedure are described in the [verification guide](README.md).

