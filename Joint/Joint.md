# Finite exterior certificates for exact open convex neural codes

Research draft · 29 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

## Abstract

A construction from forbidden binary prefixes to finite neural codes has to control every word seen outside a bounded region. Successive finite approximations can change only finitely often and still have no computable last change. We change the board used in the construction. One extra coprime multiplier allows a legal finite collection of observations to be inserted far from the origin without changing a prescribed prefix. Projective geometry puts every sufficiently distant collection on one of finitely many integer progressions. Real quantifier elimination gives a uniform stabilization test on those progressions. Together these facts give a finite predicate for the exact exterior, with one extension witnessing all its words simultaneously. We also give an explicit finite rule system for the forbidden-prefix problem and a separate executable decision procedure for the real tests.

The [finite predicate](EffectiveExterior.lean), [uniform reduction](RawSpectrum.lean) and [specification of a concrete output](ExplicitSpectrum.lean) are distinct formal results. The first two concern computability. The last is a correctness theorem for any incidence list meeting specified calibration and printing conditions.

## 1. The problem

A code on a finite set of labels is the set of membership words obtained by ranging over all points of an ambient space. A realization assigns an open convex set to each label. An effective presentation enumerates labelled rational open balls with the prescribed unions. A presentation relative to an oracle $Y$ uses that oracle in the enumeration.

Let $P_i$ be the class of binary sequences none of whose finite prefixes belongs to the forbidden set with index $i$. We use the exact program, tuple and string encodings of the previous formal development. In particular an accepted finite test need not extend to an infinite path. The aim is a single finite instance $H(i)$ with the following properties for every natural dimension $d$.

* Ordinary realization is equivalent to $d\ge 3$ and $P_i\ne\varnothing$.
* Realization relative to $Y$ is equivalent to $d\ge 3$ and the existence of a member of $P_i$ computable from $Y$.
* Effective realization is obtained by taking a computable oracle.

The [earlier uniform theorem](https://github.com/holy-liu/open-convex-codes/blob/5b90ad742dc4c87d3f41bd1b5692d066afe6d804/UniformSpectrum/UniformSpectrum.lean) establishes existence of a computable reduction. This note addresses the selection of its geometric data. The [stopping examples](https://github.com/holy-liu/open-convex-codes/blob/c9435dbc4d7baa87e7ba9ade9db189e5efd220b4/Stopping/Stopping.md) explain why an effective procedure for an arbitrary refinement of the old sensors cannot be assumed. We obtain the same spectrum specification using a new family of images.

## 2. Three steps in a new direction

Let a board have finitely many axes $j$ with positive integer multipliers $k_j$ and a finite tile set. An edge runs from $n$ to $k_j n$. Add a multiplier $q>1$ coprime to every $k_j$. A [cell](RelayBoard.lean) holds seven bits and an optional tile. At the start a bottom signal propagates horizontally and an upward signal travels three steps to a roof signal. The roof propagates horizontally. Two intermediate signals travel down. Where the bottom and the appropriate return signal meet, a tile is required. This forces all the original reachable cells. Edges between present tiles obey the old rules.

A [sheet](RelayLayout.lean) carries a bottom flag, a roof flag and a partial painting of integer addresses. The flags together require total paint on positive addresses. Sheets are selected by a function invariant along all axes. At an address divisible by $q^a$ and indivisible by $q^{a+1}$, the first four bands expose respectively the bottom data, two return signals and the roof. The first three special addresses $1,q,q^2$ also carry the initial signals.

Write $S=\{1\}\cup\{k_j,k_j^2\}_j\cup\{q,q^2\}$. Addresses $m,n$ are linked if $um=vn$ for some $u,v\in S$. Any two linked addresses use the same sheet. A linked family cannot see both band zero and band three. Indeed, if $q$ does not divide $m$, multiplication by $u$ can introduce at most two powers of $q$. Coprimality gives the same argument for a composite relay multiplier. Hence one flag can be erased and finitely much paint retained while preserving every reading of a finite pairwise linked family. The details of this **local replacement** are in [RelayFinite](RelayFinite.lean).

## 3. Inserting a whole observation

For a finite index set $U$ let the requested addresses be $m_i+t d_i$ with $m_i,d_i>0$. Group $i,j$ together when $d_i m_j=d_jm_i$. The [feasibility test](RelayRealise.lean) asks for one bounded sheet per group, never with both flags set. It checks all readings in the group simultaneously. With $m_i>q^2$ and $q^4\mid d_i$, feasibility is [invariant along the progression](RelayProgression.lean). Pull paint back by the rational dilation determined by each group, erasing paint that would have nonintegral argument. The residue constraint preserves the four bands, and the lower bound avoids the three initial signals.

Choose a common multiple $K_0$ of all multipliers, including $q$, and a common multiple $P$ of all $m_i$. For a sufficiently large integer $N$, set

$$
t=K_0PN,\qquad c_i=1+K_0(P/m_i)d_i N.
$$

Then $c_i m_i=m_i+td_i$. Every $c_i$ is coprime to all multipliers and exceeds any prescribed bound. Equal ratios give equal $c_i$. If $c_i$ divides $m_j+td_j$, it divides $d_i m_j-d_jm_i$. Taking $c_i$ larger than both products forces equality. Thus one can [insert a sheet on multiples](RelayInsert.lean) of each $c_i$ in succession. A later insertion cannot damage a reading belonging to a different group. The divisibility sets themselves may intersect. Only the designated readings need this separation. See [RelayShift](RelayShift.lean) for the exact arithmetic statement.

The insertions preserve a prescribed finite prefix and preserve relative enumerability of the color classes. Iterating over finitely many words, each time protecting the previous witnesses, produces one extension exhibiting them all.

## 4. Geometry bounds the possible progressions

A probe specifies both a coordinate shift and a panel. Its normalized coordinates are $x=X/(aW)$ and $y=Y/(b^2 W)$ after applying the shift, where $(a,b)$ is $(1,1)$, $(1,k)$ or $(k,k)$. The probe is active when

$$
W>0,\quad x>1/2,\quad x^2-1\le y\le x^2+2x+2.
$$

On this strip let $n=\lfloor x+1/2\rfloor$. Two neighboring chord tests and the data at $n$ suffice. All other cases admit tests independent of the painting. The equality convention on the half-integers and the strict inequalities in the open regions are part of the [panel lemma](PanelTest.lean). The [joint witness](JointWitness.lean) fixes one point for all the present and absent labels.

Take $K\ge1$ bounding all squared multipliers and $H=20K$. For any pair of shifts there is a common measurement of one of three types. In shifted coordinates $X'=X/W$, $Y'=Y/W$ these are $X'$, $\sqrt{Y'+eX'}$ and $(Y'+e)/(X'+f)$ with the appropriate offsets in $[0,1]$. Each is within $10K$ of $an$, $bn$ or $(b^2/a)n$, respectively. Consequently every two active addresses satisfy

$$
|u n_i-v n_j|\le H,\qquad u,v\in S,\quad u,v\le H.
$$

See [ProjectionBounds](ProjectionBounds.lean) and [ProjectionPairs](ProjectionPairs.lean). The shift comparison is essential because different labels at a single point can read different normalizations.

The [progression lemma](RelayCover.lean) takes $P=q^4 H!$ and a pivot address $N$. From $|u n_i-vN|\le H$ set $d_i=Pv/u$. Then $0<d_i\le PH$, $q^4\mid d_i$ and $|d_iN-n_iP|\le HP$. For each comparable pair the triangle inequality gives

$$
N|u d_i-v d_j|\le 2H^2P+HP.
$$

When $N$ exceeds the right side, integrality gives $u d_i=v d_j$. Subtract as many copies of the common stride vector as possible while keeping every address above $q^2$. One resulting coordinate is smaller than $q^2+1+d_j$. The pairwise inequalities are unchanged, so every initial address is at most $H(q^2+1+PH)+H$. The argument applies to an arbitrary finite number of active probes.


## 5. A stopping test and an exact exterior

For fixed bounded addresses, strides, cell readings and a proposed word, the [joint real formula](JointProgram.lean) asks for a point satisfying the measurements with the substituted addresses $m_i+t d_i$. The geometric chart is rational. Eliminate the three spatial variables. The resulting question on $t$ depends on signs of integer polynomials. For a finite list of such polynomials, one plus the maximum absolute coefficient suffices to stabilize their signs, including zero polynomials and trailing zero coefficients. [RayDecision](RayDecision.lean) also gives a computable least natural threshold for constancy on the real ray.

A common threshold $C$ exists for the finitely many frames. The [exterior table](RelayObservation.lean) at box size $N$ consists of the following words.

1. A word with a witness outside the box and no active probe.
2. A word with a nonempty active set, a bounded regular progression, a feasible coloring, and a joint witness at $t=C$.

For the upper inclusion, take a word outside a sufficiently large box. If there is active data, [capture and limit bounds](ActiveStrip.lean) make all its active addresses large. Apply the progression lemma with parameter at least $C$. If two observations are proportional, the exact stride relation links their addresses. Local replacement supplies the finite sheets. Pull them back to the initial tuple and transfer the point to $C$.

For the lower inclusion, a witness with no active probe works for every layout. For each remaining word, insert its feasible groups with $t$ above $C$ and above the bound for addresses inside the box. Constancy supplies a joint point there. It cannot lie in the box. Protect these finitely many addresses before inserting the next word. The upper inclusion still applies after the last insertion, so equality follows.

In [effective_exterior](EffectiveExterior.lean) the quantifiers place the finite tests and the word predicates before the layout and the protected prefix. The extension can depend on both. This is stronger than finding separate layouts for the individual words. The proof never needs to recognize a last change of an increasing approximation.

## 6. From a word list back to a path

The printed instance combines an interior drawing from fixed finite data with the exterior table. When a path exists the corresponding board agrees with the prescribed interior. The simultaneous extension realizes the entire list and preserves the information available to its oracle. For the reverse implication, a candidate realization must supply all negative as well as positive incidences. The coverage and guard conditions in [AtlasCheck](AtlasCheck.lean) and [WordGuards](WordGuards.lean) recover the local board constraints. Pointwise coverage can be proved before any infinite path is known. This prevents a circular dependence on nonemptiness of the input class.

[RawSpectrum](RawSpectrum.lean) packages this construction as a total computable map. Its proof still fixes a finite machine and rational calibration by existence. We give a second, specified machine to make the remaining implementation obligations explicit.

Twenty prime axes encode a row, a lock, fourteen work variables and four reference variables. The multipliers of the row and lock are $2$ and $17$. The relay multiplier is $73$. A finite coordinate register tracks capped values, comparisons and successors. The [55 local entries](PrefixPorts.lean) access ten relation symbols. Local constraints identify readings of the same tuple using the reference coordinates. Addition, multiplication, pairing, program constructors, bounded evaluation and prefix encoding are forced in the forward direction. A successful forbidden evaluation contradicts the final constraint. Conversely the literal arithmetic relations and the finite evaluations of a path satisfy all clauses. See [PrefixExclusion](PrefixExclusion.lean), [ExactComputation](ExactComputation.lean) and [PrefixBridge](PrefixBridge.lean).

To hide the path in the interior, the data are exposed at matching row and lock exponents $e$. With $e\ge4$, the interior needs only addresses up to $4(64\cdot4^e+2)+3<17^e$. [ThresholdLock](ThresholdLock.lean) proves agreement with a computable mock valuation on that whole prefix. Padding chooses $e$ whose first unpairing coordinate is the input. Reading along the indicated powers and the work axis of multiplier $3$ recovers the sequence. [VisibleEvaluation](VisibleEvaluation.lean) verifies the forward oracle bound. [PhysicalLabels](PhysicalLabels.lean) handles any surjective numbering of the physical labels, including repetitions. [ExactBoard.correct](ExplicitSpectrum.lean) proves all three equivalences in Section 1 for a calibrated, stable and faithfully printed list.

## 7. Executable real queries

[SignTree](SignTree.lean) represents a computation by a tree that asks for signs of polynomials. [ExecutableProjection](ExecutableProjection.lean) eliminates a variable using sign determination and the verified polynomial queries. At a node of the resulting one-variable tree, evaluate the sign beyond the coefficient bound. Recurse into that branch and take the larger of the current and recursive thresholds. Induction shows that this pair gives a valid threshold and eventual answer. The result need not be the least threshold. [ExecutableRay](ExecutableRay.lean) proves the specification. [ArithmeticTerms](ArithmeticTerms.lean) maintains positive denominators and accounts for division at zero. [ArithmeticTests](ArithmeticTests.lean) treats an existential natural parameter by testing the eventual branch and the remaining finite interval.

These algorithms establish termination and correctness without a practical time bound. A branch through three nested projections can be expensive even for a modest input. The first release of this note verifies the exterior theorem, the machine, the conditional list theorem and the real engine separately. The [subsequent generation theorem](Generation.md) supplies the calibration, common cutoff and printout by executable functions. The [primitive recursion proof](Primitive.md) concerns the exact list so obtained.

## Scope and dependencies

The original definitions of realization, oracle presentation, path index and geometry are in the pinned [dependency archive](Generator.zip). The [reproduction guide](README.md) describes the checks and their limits. The work is a research draft. Kernel verification concerns the displayed formal statements and their definitions. Mathematical significance, comparison with other constructions and the suitability of these definitions for a specific application remain matters for independent assessment.
