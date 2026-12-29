# An effective exterior test with a moving half-space

The [fixed construction](Joint.md) sets the extra half-space at height zero. To ask for a tail condition on the board one must let its height tend to infinity. The last marked cell can occur arbitrarily late. There is no assumed bound on that address. The result here gives a finite exterior table and an executable cutoff for this setting.

## Statement

Use the relay board with a distinguished set of marked underlying tiles. A layout is **clean from** $M$ if at every address $n\ge M$ its selected sheet has no marked paint at $n$. The half-space at parameter $t$ reads the sign of

$$2Y+Z-2(t+1)^2W.$$

Fix an admissible chart from the rational stencil, a box size $N$ at least the computed margin, and any prefix budget $B$. There is a table $A_N$, common to every eventually clean layout $L$. For each such $L$ there is an $R$ such that for every sufficiently large $t$ one can extend $L$ by finitely many insertions to a layout $V_t$ with all of these properties.

* The layout agrees with $L$ through $B$ and on the original reachable component.
* It is clean from $R$. In particular it is clean from $t$ when $t\ge R$.
* Its exact exterior image at height $t$ is $A_N$.

The table is independent of $B,L,R,t$. The layout witnessing it can depend on $t$. This order of quantifiers matters.

The abstract theorem is [Sweep.saturate](SweepInsertions.lean). The moving half-space specialization is [RoofObservation.exact_exterior](MovingRoof.lean). For the concrete stencil, [compiled](RoofSignals.lean) supplies the real tests and [stable](RoofCutoff.lean) verifies their common cutoff. The required box bound is the former geometric capture bound applied to `farBound` at that cutoff. The palette and marking predicate do not enter the numerical cutoff.

## The order of the limits

Along a bounded progression of addresses, let $P(j,t)$ express existence of the required spatial readings at distance parameter $j$ and height $t$. Separate the sign of $W$ and the truth value

$$[W\ge0]\ \longleftrightarrow\ [2Y+Z-2(t+1)^2W>0].$$

For each fixed point the latter reading is decreasing in $t$, including the case $W=0$. After both readings have been specified, existence of a point is monotone in $t$ in a direction fixed by the requested bit. We recover the original half-space bit by taking the equivalence of the two readings.

Write $\forall^\infty$ for “for all sufficiently large natural numbers”. There are two tests.

$$F(P)=(\forall^\infty j)(\forall^\infty t)\ P(j,t),\qquad
L(P)=(\forall^\infty t)(\forall^\infty j)\ P(j,t).$$

For example, $j\le t$ passes the first test only. The reverse inequality passes the second test only. A shared limit taken along a diagonal would accept both inequalities and would lose this distinction.

For observations with active probes, accept a feasible frame passing $F$, or a frame feasible with entirely unmarked paint passing $L$. With no active probe, use eventual occurrence outside the box. See [the bounded formula](SweepInsertions.lean).

## Why these tests are exhaustive

Let $C$ be a distance from which eventual acceptance in height implies $F$. Fix any further bound $D$. The [corner lemma](SweepLimits.lean) proves

$$
(\forall^\infty t)(\forall j\ge C)\quad
P(j,t)\ \Longrightarrow\ F(P)\ \lor\ (j>D\land L(P)).
$$

In the increasing case a hit persists at every larger height. In the decreasing case first consider the finitely many positions through $D$. At each of these positions the answer eventually stabilizes. If $L$ fails, choose a height at which the row of answers does not eventually accept. This row stabilizes in distance, so it eventually rejects. At all larger heights the same distance tail still rejects. That leaves only a finite interval of positions, handled in the same way as the first $D$ positions.

Use the lemma simultaneously on the finitely many possible frames. If the layout is clean from $M$, take $D=Mq^2$ where $q$ is the relay multiplier. Beyond this point all directly read paints and the paints consulted one or two relay levels below are clean. To obtain a finite feasible sheet, trim a linked component, discard every marked paint and pull back along the progression. Discarding marked paint cannot change these requested readings. The factor $q^2$ is needed because the two relay signals may query addresses $n/q$ and $n/q^2$. See [QuietInsertions](QuietInsertions.lean) and [the upper bound](SweepLimits.lean).

## Why one realization covers the whole table

Insert all the words passing the first test at fixed, sufficiently distant positions. Preserve the earlier witnesses at each step. Their readings persist for all sufficiently large heights. This finite batch can move the last possible mark. Choose a clean bound $R$ **after** these insertions.

Now choose a height large enough for the upper bound at $R$, for the fixed witnesses and for all the second tests. At this height insert the remaining words using entirely unmarked sheets. The insertion multipliers can be arbitrarily large and each step retains the previously fixed finite observations. These insertions preserve the same $R$. The upper bound therefore still applies to the final layout. In particular, the height is never raised in response to a second-pass insertion.

## Computation

[DoubleLimit](DoubleLimit.lean) combines two sign programs, with distinct parameters and the same three spatial variables. It projects the three spatial coordinates, follows the eventual sign branch in one parameter, then computes an integer cutoff for the remaining univariate tree. Reversing the programs gives the opposite order. The proof follows the selected branch at each step.

[RoofCutoff](RoofCutoff.lean) takes a finite maximum over all bounded address motions, measurement patterns and two additional bits. A finite union commutes with the eventual tests here because the alternatives stabilize. The procedure avoids any search for the last occurrence of marked paint. [SafeSeeds](SafeSeeds.lean) checks the unmarked feasibility restriction by testing sparse sheets at the keys actually used on each sample.

The formal result concerns the stated relay observation systems and calibrated geometry. It gives no practical bound on the size of the finite search. This step alone does not prove that a particular marked board represents a prescribed arithmetic predicate.
