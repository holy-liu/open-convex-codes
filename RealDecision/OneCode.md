# One exact convex code per input

> Historical appendix from the [Arithmetic release](https://github.com/holy-liu/open-convex-codes/tree/f8574d1413e5d8ffdfb316347908c2ea226706af/Arithmetic). Status claims in this appendix refer to that release. The [current proof](Recognition.md) discharges the outstanding assumptions.


## A proof draft for two recognition problems

A finite input consists of a number of labels and a finite list of words. A word is the set of labels present at a point. We add the empty word by convention. All and only the prescribed words must occur. Write $R_d$ for realizability by open convex subsets of $\mathbb R^d$. Write $E_d$ for the same question with the additional requirement that one program enumerate the open sets as unions of rational balls, uniformly over the finite set of labels. Centers have rational coordinates with a common denominator and radii are $1/(m+1)$. Write $R_*$ and $E_*$ for existence in some finite dimension.

**Proposed theorem.** For every fixed $d\ge3$, $R_d$ and $R_*$ are $\Sigma^0_2$-complete under computable many-one reductions. The sets $E_d$ and $E_*$ are $\Sigma^0_3$-complete under the same reductions. For each of the two lower bounds one reduction works simultaneously for all such dimensions and for unrestricted dimension. The reduction for the effective version can differ from that for the ordinary version.

This is a mathematical argument for review. It uses the earlier Lean development and the new modules in this package. The final computability arguments about real algebra and computable points are given here in ordinary mathematics. The Lean theorems still have explicit hypotheses there. No claim of independent verification, priority or publication is made.

### 1. Inputs from the earlier development

The following is the interface used below. This draft relies on the proofs in the linked sources for these facts.

* [Statements.lean](Statements.lean) gives the uniform ordinary upper bound. [EffectiveUpper.lean](EffectiveUpper.lean) gives the effective upper bounds, including the unbounded-dimension version. A single index enumerates the balls. Convexity, missing words and required words are all checked in that theorem.
* A finite system has a fixed alphabet, one initial condition, edge rules along multiplication by distinct primes, and a goal at index $k_i^e$. A full run assigns a tile at each integer and satisfies the rules starting at 1 and on all positive indices. Only a goal and absence of marked tiles sufficiently far out are needed in addition to produce a three-dimensional drawing. The opposite direction extracts a run on reachable indices. See [Three.lean](Three.lean) and [Hierarchy.lean](Hierarchy.lean).
* For a $\Sigma^0_2$ set $P$, [MultipleRows.lean](MultipleRows.lean) supplies a single fixed template, a reference coloring and histories of finitely many true rows. At request $j$, a compliant template realization implies $P(\operatorname{unpair}(j)_2)$ in any dimension. A true row can be appended beyond any fixed prefix. The finite values of the proposed run are primitive recursive even when the request is false.
* For $\Sigma^0_3$, [BinaryExtension.lean](BinaryExtension.lean) reduces the input to a program $c$ asking whether the prescribed partial binary output has a total computable extension. The convention assigns 1 to output zero and 0 to all other halting outputs. [EffectiveBoard.lean](EffectiveBoard.lean) implements this with two fixed sensors. [OrbitRead.lean](OrbitRead.lean) shows how to recover a computable extension when the color labels are c.e. open and the required orbit is computably approximable.

A template alone can allow many different exact codes. The rest of the argument determines a particular finite set of words, tests it effectively, and in the second problem removes the orbit hypothesis by calibration.

### 2. Fixed rational data

Choose the finite tests and chart before choosing a history. For any one fixed system, these choices can be made rational.

1. In `size_exists` take $m=1+\max_i k_i$ and width $1/(100(1+m))$. The second size parameter is an integer exceeding the displayed polynomial bound in the source. All shifts, chord and tangent constants then have rational coefficients.
2. The eventual test-set requirements have rational finite witnesses. This uses their construction, since an arbitrary eventual property of finite sets need not have such a witness. Start with the coordinate forms $X,Y,W,Z$ and zero. The derivations for addition and negation call `calibrate` and `calibratePair`. The latter lists six finite pencils formed with lifts, coordinate axes, addition and the rows $h$ and $k+(2-i)h$. The former uses the extra axis to handle dependent pairs. All these operations preserve rationality. Subtraction and integer multiples follow by iteration. In `ready` and `Shift.focusList` the required forms are sums, differences and integer multiples of the original coordinates, including the beam forms $r=x_i-mw_i$ and $q=y_i-nw_i$. Take the union of these finite lists. For Section 6 also include the tests in `Seven.layout`, built by the same operations. The proofs by finite intersection work on every superset of the listed tests.
3. For each triple of tests of rank $r\le3$ the restriction of the triple to the three directions of the affine chart must still have rank $r$. A nonzero minor gives an open condition, and one can choose directions hitting an image basis. Thus each required rank condition holds on a dense open set. Their finite intersection meets the open neighborhood of the standard directions supplied by `Slice.stable`, and that intersection contains rational directions $D$. The fixed affine offset belongs to the linear image of every triple, so this gives `Rich`. There are finitely many active words. Retain one witness for each, then choose an integer $R$ larger than all their first coordinates. Use the chart $f=\mathrm{clip}(D,R)$, which takes value zero outside the strict half-space. This is exactly the construction in [FullImage.lean](FullImage.lean), with a choice of witnesses made before extracting the exterior.
4. A finite alphabet can be relabeled by an arbitrary fixed numbering. The finitely many orderings for the base and one slot are constants. The variable part of the numbering is the explicit block ordering in `Board.ord`. The template validity test is primitive recursive by `Board.Check.valid`. Its finite truth tables can be fixed nonuniformly for the chosen system.

The argument proves existence of a computable reduction for each source predicate. It does not recover the finite constants from an index of that predicate. No claim about feasible complexity is needed.

### 3. Locality for all slot labels

Write $(x_i,y_i,w_i)$ for the homogeneous coordinates in projection $i$. Starting with $(X,Y,W)$, either no coordinate changes, or exactly one of them receives the addition $Z$. For a natural number $n$ put a point in $B_n$ if for some $i$

$$
w_i>0,\qquad w_i\le2x_i,\qquad x_i\le n w_i,\qquad y_i\le n w_i .
$$

There is no lower bound on $y_i$. The sets are increasing. A second projection $j$ can have a very small denominator. Nevertheless if $w_j,x_j>0$, then

$$
 x_j\le n w_j\quad\text{or}\quad y_j\le2(n+1)(x_j+w_j).
$$

For equal weights, one of $x$, $y$ or $x+y$ is shared between the two projections. For different weights there are three possibilities. The unshifted and weight-shifted projections share $x,y$. The horizontal and weight shifts share $y,x+w$. The vertical and weight shifts share $x,y+w$. Substituting the four defining inequalities proves the alternative. All ordered pairs are checked in `CrossReadout.cross`.

At a color observation let $x=x_j/(a w_j)$, $y\le y_j/(b w_j)$ with $1\le a\le b$. The carrier imposes $x>1/2$ and

$$
 (2m+1)x-m(m+1)-1/100<y\qquad(m\ge0).
$$

Either $x\le n$ or $y\le2(n+1)(x+1)$. The chord at $m=2(n+1)$ in the second case forces $x\le 2(n+2)$. This also applies to the translated carrier, which reduces the vertical coordinate. Hence only indices through $4(n+2)+3$ must be tested. For a truncated test one must **impose** the horizontal bound as well. This prevents a truncated formula from introducing distant false positives.

An input slot at position $j$ exempts just the tangent at $m=k_i^j$. When the exemption matters, the chord and the violated tangent imply $x\le m+1$ and both unscaled arguments of the hue predicate are at most $2(m+1)^2+2$. Therefore, outside

$$
 B_{k_i^2(2(k_i^e+1)^2+2)}
$$

every slot $j\le e$ has exactly the all-false reference word. This is one word shared across slots at the point, and may vary from point to point. The exterior records it **jointly** with every base bit. [CrossReadout.lean](CrossReadout.lean) proves the comparison, the common cutoff and this precise exterior claim.


### 4. Selecting the exact word set and deciding membership

The histories are preordered by extension of a finite locked prefix. They support full runs with finitely many marked positions. Every history has extensions locking any prescribed finite number of further positions at their current values. In the ordinary construction the order locks rows through a cutoff. The bound $e<k_1^b k_0^e$ then locks all relevant tiles. In the effective construction the locked objects are tile values themselves.

For each history, the only observation changing with the threshold $t$ is the strict roof test
$$
H_t(v)=[\,2Y+Z>2(t+1)^2W\,].
$$
Include the fixed bit $[W\ge0]$ and observe its equivalence with $H_t$. This equivalence decreases with $t$ even at $W=0$. The roof can be recovered from the two bits. For each fixed subset of the chart the finite image eventually stabilizes. Indeed for every other fixed word the presence of the decreasing bit can only disappear and its absence can only appear. This does not require uniform convergence at individual points.

Apply `ExactWindows.window_selection` in [Stabilization.lean](Stabilization.lean) to the exterior of $B_n$. The freeze hypothesis follows from Section 3. It gives a history $p$, an integer $N$ and one finite joint exterior $A$. For every extension $q$ of $p$ and every $n\ge N$, there is a continuation of $q$ whose exterior equals $A$ at all sufficiently late thresholds. This quantifier order allows a different continuation for each input.

Take $n=N+k_i^2(2(k_i^e+1)^2+2)$. Given a proposed finite coloring $c$ through $4(n+2)+3$, form the union of

1. the eventual joint image on $B_n$ using $c$, including all variable slots and the roof, and
2. the lift of $A$ that copies its one slot word into all $e+1$ positions.

On a successful input lock $c$ and the goal, then apply the exterior theorem. Choose one threshold large enough for the interior, exterior and eventual absence of marked tiles. The drawing for that continuation has exactly the union as its image by `FullImage.realize`. On an unsuccessful input no successful continuation is needed to compute the union.

**Deciding the interior.** For a candidate word $w$ let $F(c,t,x)$ be the full truncated word, with the roof threshold now real. Its membership criterion is

$$
 \forall M\in\mathbb R\ \exists t\in\mathbb R\ \exists x\in\mathbb R^3\quad
 M\le t\ \land\ f(x)\in B_n\ \land\ F(c,t,x)=w .
$$

Here $B_n$ tests the first four coordinates of $f(x)$. Every absent label contributes the negation of its test. The eventual integer image implies the formula. Conversely, take $M$ equal to an integer stabilization threshold. For a witness $t\ge M$, choose an integer $m\ge t$. At this *same point* the roof bit at $t$ agrees with at least one endpoint $M,m$, since it is monotone in one direction on nonnegative thresholds. Both integer images are already equal. [LastTest.lean](LastTest.lean) proves this equivalence, including the bounded color replacement.

All bounded tests unroll to finite Boolean combinations of polynomial sign tests. Division by projected weights occurs only in branches with strictly positive weight. The fixed chart and the clipping test are rational. Clear the positive denominators, or introduce variables for the quotients. Powers of fixed primes at known integer indices are computed before forming the real formula. The exterior is a fixed finite table with an explicit copying operation. Thus membership is decidable by effective real closed field quantifier elimination. For an algorithm see [Perrucci and Roy](https://arxiv.org/abs/1609.02879). The external result supplies the decision procedure in this mathematical proof. The [Isabelle/HOL formalization by Kosaian, Tan and Platzer](https://arxiv.org/abs/2209.10978) is separate from this Lean development.

Enumerate sublists of the label range and retain exactly those passing the membership test. Check template validity including the obligatory empty word. On failure return a fixed impossible instance. One exists since ordinary recognition is undecidable. This branch also rejects effective realizations. For positive inputs the actual drawing includes the empty word and passes the validity check. [ExactRequest.lean](ExactRequest.lean) proves serialization, computability conditional on the test, and correctness for positive drawings.

### 5. Ordinary lower bound

For a source predicate $P$ at level two, use the history $p$ of Section 4. Given $x$, set $j=\operatorname{pair}(p.\mathrm{cut}+1,x)$. Compute the finite colors of the reference run marked on the rows of $p$ and on $j$, independently of whether $P(x)$ holds. This is `ExactRequest.guess_pr`. Construct the single list of Section 4 at length $j$.

If $P(x)$ holds, the appended row is true. Its goal and all finite colors can be locked in a true history, yielding a three-dimensional drawing with that exact list. For the reverse implication, any realization in any finite dimension of a valid output makes the template compliant. `MultipleRows.Plan.models` recovers $P(x)$ since the second projection of the request is $x$. A rejected output has no realization. Pullback along the projection onto the first three coordinates handles all larger dimensions. This proves the ordinary lower bound, subject to the rational choice and algorithm arguments in Sections 2 and 4. The precise formal endpoint is `ExactRequest.single`.

### 6. Effective recovery from seven pairs of labels

Let a c.e. open realization of a valid exact code be given. The proof of `TransferCE.decode` turns it into a drawing retaining a c.e. description of every base label. Homogenize the drawing to the positive last-coordinate cone in $\mathbb R^{d+1}$. For every sign label, rational points of its homogeneous open set are c.e. uniformly. Divide the first $d$ coordinates by the positive last coordinate and test membership in the enumerated balls. Semidecidability of strict rational distance inequalities suffices.

The device of the drawing has separating linear functionals and normalized readings $L_h$ for coordinate forms $h$. A strict separator has the prescribed strict signs on the two open sides. A weak separator obeys only the corresponding weak inequalities. Use the following seven forms, with their two sides each,
$$
 W,\quad X,\quad Y,\quad Z,\quad X+W,\quad Y+W,\quad Z+W .
$$
The template also contains the auxiliary finite pencils needed to calibrate these tests. The seven pairs alone need not force calibration in a different template.

**Pinning one direction.** For each listed $h$ we have calibrated addition $L_{h+h}=2L_h$. Replace the separator of $h$ by an arbitrary strict separator of the same two sets, leaving every other separator unchanged. The profile hypotheses use the open sets, so still hold. The definition of $L_{2h}$ uses the separator of $2h$, an extra axis, and their sum with that axis. All three are unaffected since $h\ne0$. Thus the new $L_h$ must coincide with the old one and the chosen strict separator is positively proportional to $L_h$. If $g$ is only weak, $L_h+g$ is strict. This implies $g$ is proportional to $L_h$, allowing zero. See [RigidRead.lean](RigidRead.lean).

**One common scale.** Choose a rational homogeneous point $p$ in the positive $W$ label. It exists by the profile conditions and openness. Write $\rho=L_W(p)>0$. Impose the weak constraints on a tuple $g_X,g_Y,g_Z,g_W$, with $g_W(p)=1$ and the constraints for $h+W$ imposed on $g_h+g_W$. The true tuple $L_h/\rho$ satisfies all of them. For uniqueness first pin $g_W$. For $h=X,Y,Z$, evaluate on the weight direction in the lifted frame where $L_W=1$ and $L_h=0$. Proportionality forces $g_h=0$ there. Hence $g_h+g_W$ there equals $1/\rho$, fixing the scale for $L_{h+W}=L_h+L_W$. Subtraction recovers $g_h=L_h/\rho$. This is `Seven.seven` in [Seven.lean](Seven.lean).

**Computing the tuple.** This step uses nonuniformity in the particular realization, as allowed when deriving the existence of a computable extension. Fix one integer $K$ strictly bounding the finitely many true coefficients. There is no need to search for a correct bound. In the compact rational cube $[-K,K]^{4(d+1)}$ impose the normalization and enumerate the weak linear inequalities from rational points of the fourteen open sets. Satisfying all sampled inequalities implies satisfying them on the open sets by density and continuity. Their common solution is the singleton just proved.

For precision $2^{-m}$ successively add the enumerated constraints. At each stage compute coordinate extrema of this nonempty compact rational polytope by rational linear programming, or decide whether two solutions differ by at least $2^{-m}$ in any coordinate. Use stages bounded in enumeration time, even if no fresh constraints appear. Eventually all coordinate diameters are below tolerance. Otherwise nested compactness on the product of two cubes gives two different solutions to all constraints. Output a rational feasible tuple. This computes the four normalized linear forms. `RigidRead.finite_pin` verifies a finite-observation compactness principle. The actual rational constraint enumerator and optimization algorithm are paper arguments.


### 7. From normalized forms to a computable orbit

Let $P_0$ denote the homogeneous projection with the four readings as its coordinates and put $G=P_0/\rho$. The unknown factor $\rho$ need not be computable. Use the dense coordinate set
$$
 Q=\{v\in\mathbb R^{d+1}\mid \rho v\text{ has computable coordinates}\}.
$$
The identity $G(\rho v)=P_0(v)$ is crucial. Using ordinary computable coordinates for unscaled $v$ would implicitly assume a computable $\rho$.

Here are the five properties in `DenseOrbit.Atlas`. They are proved mathematically for this $Q$.

1. On any required kernel $q(P_0(v))=0$ points of $Q$ are relatively dense. After multiplying the vector by $\rho$, solve a homogeneous system over the field of computable reals, with coefficient matrix $qG$. Rational combinations of a basis computed over that field are dense in the real kernel.
2. Let a point $x$ belong to the affine span of three points of $Q$, and let it be cut out there by $r(P_0(x))=s(P_0(x))=0$. Suppose the two forms have trivial common kernel on the difference space. Scale the three points by $\rho$. Solving for the affine coordinates of $\rho x$ is a consistent linear system over the computable reals. It has a solution in that field, and uniqueness of the resulting point places $x$ in $Q$. The field argument requires no uniform zero test on names of computable reals. For each fixed finite system one can fix its rank and nonzero pivot minor. A nonzero computable real has a computable reciprocal by searching for a positive lower bound on its absolute value.
3. For a required normalization by a positive form $t(P_0(x))$, this value is computable when $x\in Q$. Dividing $x$ by that value preserves $Q$.
4. The same affine linear argument gives relative density in the fiber $P_0(x)=(1,1,1,0)$. Consistency in the open carrier is supplied by the seed theorem, so that carrier contains a seed from $Q$.
5. For $p,a,x,y\in Q$ and computable positive integers $m=m(j)$ the homogeneous vector
$$
 v_j=p+(m-1)(a+x)+(m^2-1)(a+y)
$$
has uniformly computable scaled coordinates $\rho v_j$. When the last coordinate is positive, divide by the scaled last coordinate, which cancels $\rho$. The search for a positive bound may depend on $j$ and terminates for each $j$. Approximate each coordinate to within $1/((d+1)(n+1))$, then use a common denominator. This gives Euclidean error at most $1/(n+1)$ as required by `OrbitRead.computablePoints`.

It remains important that real calibration points may be replaced by these points **without losing the anchor conditions**. In [DenseOrbit.lean](DenseOrbit.lean), `focus_dense` first finds the three open corner patterns on the prescribed kernel slice. Each can be witnessed in $Q$ by property 1. The pencil triangle theorem on the affine span of these three witnesses yields the focus with both the exact active ray and the required closure properties. The patch theorem makes the two chosen separators jointly injective on its difference space. Their zero sets agree with the corresponding calibrated projection equations, so property 2 applies. Normalize by property 3. Apply property 4 to the seed, and property 5 to the resulting frame. The positive denominator comes from carrier membership at reachable indices.

Thus every drawing with c.e. base labels has a world with the needed center and computably approximable samples. Given a computable sample, membership in an enumerated open ball is semidecidable by strict distance comparison. The finite color labels contain exactly one correct color there. Dovetailing discovers it and computes the bit on each required row. The tail gives a fixed starting time, allowed as another finite constant in this direction. `OrbitRead.recovery` recovers a computable binary extension. This proves the reverse implication for effective recognition.

### 8. A fresh effective row and a single output

Fix the two-sensor system and the rational data of Section 2. Take histories to be effective full runs with the canonical two sensor fields, an eventual absence of marked cells, and a cutoff. Order them by agreement through the earlier cutoff and extension of the cutoff. They are nonempty using the constant-zero program with its computable extension. Increasing the cutoff without changing the run gives the locking property.

Apply Section 4 to this preorder to get $p,N,A$. Given $x$, use the reduction of [BinaryExtension.lean](BinaryExtension.lean) and pad its program by composing it on the right with a fixed number of identity programs. The resulting code number $e$ exceeds the cutoff of $p$, with identical partial semantics. The padding is primitive recursive for fixed cutoff. Form the interior size $n$ and let $b=4(n+2)+3$.

In a successful case, graft the new program's canonical run with a computable path onto the row whose zeroth prime valuation is $e$. Use delay $b+1$. Keep the old run on every other row. Edges in directions other than the zeroth stay on one row. On a zeroth-direction edge the two sensor fields agree with the canonical reference fields on both endpoints. The remaining edge obligation there is a local test at the source. Thus all constraints persist. The new run is effective, the union of the two finite sets of possible marked positions is finite, and the old prefix is preserved since the zeroth valuation of $m$ is at most $m$. Lock the new goal and the finite coloring. These facts are verified by `Graft.combine` and `Graft.extend`.

For **every** input the tiles through $b$ are computable without a path. The old history is effective, and on the new row no cell through $b$ has become live, since the time valuation is at most $b$. The flags there are the explicit values in `Graft.mock`. Moreover each program has a possibly noncomputable total extension in ordinary set theory, so the comparison run in `Graft.sim` always exists. The finite color replacement `LastTest.decision` permits using the mock values to evaluate its interior. Consequently `TransferCE.listable` holds for the chosen rational data.

For a positive input, Section 4 now supplies an exact drawing from an effective full run at one finite threshold. Every label of this drawing is c.e. open. Sign and roof labels use rational strict inequalities. For a carrier or hue, exhaust the projected coordinate $x$ by strict bounds $x<2(k+2)$ for natural $k$. On the $k$-th piece use `LocalReadout.truncate` with its finite list of chords and tangents, computed from the run. The uncolored carrier uses a constant matching color. Translation and dilation preserve the description. Exceptional labels use a strict quadratic inequality. Intersect with the strict clipping half-space, since the zero image belongs to no label. Each piece is an effectively given open semialgebraic set. Enumerate the rational balls whose closed balls are contained in a piece, using real quantifier elimination to test containment. Every point in an open piece lies in a ball of the specified basis with closure inside it, by density of rational centers and the arbitrarily small allowed radii. For each $d\ge3$ first pull the piece back by the surjective linear projection onto three coordinates, then enumerate balls in that dimension. Finite interleaving gives a single program for all labels. This proves `TransferCE.enumerable`.

Conversely, any effective realization in any finite dimension of the output gives the computable extension by Sections 6 and 7, hence the input is positive. The same fallback convention as in Section 4 handles invalid lists. This finishes the proposed effective lower bound. [TransferCE.lean](TransferCE.lean) and [DenseOrbit.lean](DenseOrbit.lean) prove the implications from the explicit chart, listability, enumerability and coordinate hypotheses to the classification.

### 9. Audit boundary

The new formal results include the four-projection estimates, full joint image selection, a finite word formula with real quantifiers, serialization and conditional computability, a delayed effective row, a unique normalized system of readings, focus points in suitable affine slices, and the conditional classification. The following steps still rely on ordinary mathematical proofs in this draft.

* Carry rationality through the finite test-set and chart construction and supply those witnesses in the formal theorems. The unrestricted existential choices in the Lean statements alone do not guarantee rationality.
* Encode the bounded geometric tests as real closed field formulas and connect a verified decision algorithm to Lean's computability predicates. The formula equivalence alone is insufficient for that step.
* Formalize the rational-ball enumeration for the forward drawings and the compact rational search for the four normalized readings. Prove the coordinate closure facts of Section 7 for the specific representation of computable points in the package.

The proof does not provide a practical generator for the nonuniform constants. It does not identify any curator acceptance or establish that these results are new in the literature. The geometric construction builds on the pencil and calibration ideas credited in the [earlier repository](https://github.com/holy-liu/open-convex-codes/tree/4505a768b014b423690c6ecb5d8839211a58d22c), including [Ian D'Ambrosio's preprint](https://hexagonmath.org/2612.05265v1). See also the comparisons with Zhenyu Sun in the [previous note](https://github.com/holy-liu/open-convex-codes/blob/4505a768b014b423690c6ecb5d8839211a58d22c/UniversalTrace/UniversalTrace.md). The results here use the open-set convention with the empty word required.

