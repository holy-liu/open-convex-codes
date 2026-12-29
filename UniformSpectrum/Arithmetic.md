# A common arithmetic test for exact convex code recognition

> Earlier manuscript. See the [uniform index theorem](Uniformity.md) for the resolution of the uniformity question. Links to the joint audit have been updated.


> Historical appendix from the [Arithmetic release](https://github.com/holy-liu/open-convex-codes/tree/f8574d1413e5d8ffdfb316347908c2ea226706af/Arithmetic). Status claims in this appendix refer to that release. The [current proof](Recognition.md) discharges the outstanding assumptions.


This note accompanies the Lean modules listed in the [verification guide](README.md). The problem and the preliminary geometric construction are described in [One exact convex code per input](OneCode.md). The current results supersede parts of the audit boundary in that earlier draft.

## 1. Results and hypotheses

The two recognition problems use finite lists of words. A realization consists of open convex sets with exactly the prescribed incidence patterns, with the empty word included by convention. The effective version additionally requires a common enumeration of tagged rational balls. The dimension can be fixed in advance at any $d\ge 3$, or left unrestricted.

The verified reductions now have the following form. Let $U$ be the arithmetic predicate in Section 3.

* If $U$ is computable, ordinary recognition is $\Sigma^0_2$-complete under computable many-one reductions. For each source predicate, a single output function works simultaneously in all the dimensions above and in unrestricted dimension. See [ordinary](ArithmeticBridge.lean) and [the precise statements](ReviewUniform.log).
* Under the same hypothesis, both the effective candidate list and the enumeration of the open sets of any successful effective run follow in Lean. For the converse, fix a kit and a subfield $K$ satisfying the two conditions in Section 6. With these hypotheses the effective recognition problems are $\Sigma^0_3$-complete under computable many-one reductions. See [classification](NormalizedRead.lean).

The hypotheses occur as arguments of the theorems. They are not consequences of the axiom reports. The formal results do not yet give either unconditional classification.

## 2. Rational witnesses

A rational point in a product of real lines has rational coordinates. A form is rational if it sends rational points to rational numbers. In particular its coefficients on the standard basis are rational.

In [RationalSetup](RationalSetup.lean), filter each finite set of proposed tests by this predicate. The pushforward of the directed limit of finite sets admits every prescribed rational test eventually and contains only rational tests. The pencil operation preserves rationality since each auxiliary row is a sum of one form and an integer multiple of another. The spare-coordinate calibration also uses only rational forms. Taking finite intersections therefore supplies all calibrations, all four focus conditions and the seven pairs of linked sign labels in a single finite set. The width is chosen as $1/(100(1+m))$.

For each of the three chart directions in sequence, the required pivot conditions hold on a nonempty open subset of the relevant neighbourhood. Density gives a rational choice in that subset. The finite cutoff can be enlarged to a natural number. The chart then works for every input, run and threshold. The proof reuses the same chart throughout image selection. The witnesses can depend on the fixed source problem. Uniform synthesis of all these finite constants from a source program is a separate question.

## 3. A four-input arithmetic language

[FieldProgram](FieldProgram.lean) defines finite stack programs encoded by lists of pairs of natural numbers. A program can push a natural literal, read one of $t,x_1,x_2,x_3$, perform arithmetic including totalized division, or compare and combine truth values. The stack initially contains no entries. Acceptance means that the final stack is exactly $[1]$. The semantics specifies the result of every instruction even on a stack with too few operands.

For an encoded program $c$ define

$$
U(c) \quad\Longleftrightarrow\quad
\forall M\in\mathbb R\;\exists(t,x)\in\mathbb R\times\mathbb R^3,\quad
M\le t\quad\text{and}\quad c(t,x)=[1].
$$

The four inputs count the variables of the program. The bound $M$ is an additional outer variable in this displayed sentence. The witness $x$ can depend on $M$.

The compiler works with a family of programs indexed by discrete data. Its invariant quantifies over every initial stack, so separately compiled expressions compose. Variable-length conjunctions use computable recursion on a natural input bound. All iterations are unrolled before the real variables are evaluated.

[WordCompiler](WordCompiler.lean) proves this translation for the finite test of the entire joint word. The finite colors are supplied as computable equality predicates. Both positive and absent labels are checked at the same point. The external finite table is handled by a finite disjunction and a bounded comparison across every slot. A match in this table accepts for arbitrarily large $t$. Otherwise acceptance requires the internal test with the moving roof. The compiler theorem itself has no decision hypothesis for $U$.

For the ordinary construction, the colors come from the requested row. For the effective construction, the mock colors agree with the comparison run up to the proved bound, even when a computable path is unavailable. [ArithmeticBridge](ArithmeticBridge.lean) proves both translations on the discrete input consisting of an index and a candidate word.

## 4. Effective open sets

[BallCompiler](BallCompiler.lean) uses an approximation $f_n$ to a spatial predicate $P$. Each $f_n$ implies $P$. Every point of $P$ must have a neighbourhood on which all sufficiently late $f_n$ hold. No effective modulus of local convergence is required.

Project the first three coordinates of Euclidean space onto the triple with the maximum metric. This linear map is surjective and contracts distances. For a candidate ball of radius $r_n=1/(n+1)$, test the entire open cube of radius $r_n$ about its projected center against $f_n$. A failure is an existential spatial test with no dependence on $t$, so a failure is equivalent to unbounded acceptance by the counterexample program. If $U$ is computable, this decides the certificate. Finite tagging then gives one program for all labels.

Every certified ball is sound. Conversely choose $n$ large enough for local validity and with $2r_n$ smaller than the neighbourhood radius. Choose a rational center strictly within $r_n$ of the point. The projected cube lies in the neighbourhood by the triangle inequality. The center mesh and the radius parameter can vary independently.

[OpenLabels](OpenLabels.lean) constructs these approximations. For color and carrier labels, positive weight and the strict lower bound on the projected horizontal coordinate hold throughout an open neighbourhood. Two additional strict linear bounds place that neighbourhood inside the finite test box for all sufficiently large indices. The finite and infinite tests then agree. The exceptional sets, signs and fixed roof have direct finite tests. Thus the same arithmetic premise suffices both to output the exact list and to enumerate the open sets of a successful effective run.

## 5. Exact slices and the common scale

[SliceField](SliceField.lean) gives a density argument that tolerates exact equations. Let $Q$ be dense and closed under addition, subtraction and multiplication by scalars in a subfield $K$. Suppose $Q$ is dense in an affine set $A$ in the relative sense, and a linear functional $f$ maps $Q$ into $K$. Intersect $A$ with $f=b$ for $b\in K$. If the known points of $A$ already satisfy the equation, use their density. Otherwise choose a known point $z$ in $A$ with $f(z)\ne b$. Near any target point of the slice, use

$$
y\longmapsto z+\frac{b-f(z)}{f(y)-f(z)}(y-z).
$$

The map fixes the target and is continuous there. It maps nearby known points of $A$ to known points of the exact slice. Iteration gives the seed with four exact coordinates. In the plane generated by three known points, first use rational affine parameters for density and then impose the two equations. Uniqueness on the plane forces the intersection point to be known.

For a scale $t>0$ use $Q=tK^{d+1}$. The four normalized linear forms are determined by their $4(d+1)$ coefficients. The proof expands vectors in the Euclidean basis, transfers the sign constraints via the linked labels, and recovers the same scale on all four forms. Projective division cancels this scale. The only remaining orbit calculation uses a quadratic expression in the specified integer index.

## 6. Formal boundary

[NormalizedRead](NormalizedRead.lean) constructs a rational point in the positive weight label and applies the uniqueness theorem for the seven pairs. Its final theorem takes three substantive computability hypotheses.

1. `ComputablePred FieldProgram.unbounded` decides the arithmetic predicate above. A formal decision procedure must handle the complete program semantics, including division at zero and the order of the outer quantifiers.
2. `SliceField.Computes K` gives computable rational approximations to the projective samples of the quadratic curves with coefficients in $K$ and positive denominators.
3. `SliceField.Extract K u` places the finitely many coefficients of the uniquely normalized solution in the same field $K$, given the c.e. open labels and a rational normalization point.

The intended field for the last two conditions is the field of computable reals. The proofs still need to construct the field with the required effective operations and certify the search for the normalized coefficients.

## 7. Finite precision without a coefficient bound

[FiniteSigns](FiniteSigns.lean) proves an additional theorem towards extraction. For any prescribed $\varepsilon>0$ there exists a finite family of observed signs such that the system of weak sign inequalities and the exact normalization equation has a solution and all its solutions have pairwise distance less than $\varepsilon$. The result applies to any dense sampling set, in particular to rational points. The metric is the product metric on four continuous dual spaces.

Here is why no initial bound on the coefficients is necessary. The full normalized family has a unique solution $q$. Density and openness extend the weak inequalities from the samples to the whole sign regions. On the sphere of radius $\varepsilon/2$ about $q$, intersected with the normalization hyperplane, every point violates at least one sample inequality. The violations are open. Compactness gives finitely many that cover that part of the sphere. Any feasible point on or outside the sphere would yield a feasible point on the sphere along its segment to $q$, by convexity. This is impossible. The resulting diameter bound follows from the triangle inequality.

This is an existence theorem for finite constraints. It does not supply a verified program for finding them or for deciding the diameter condition. It is an independent supporting lemma and is not used to discharge `Extract` in the joint theorem.

