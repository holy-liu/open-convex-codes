# One exact code for paths with finitely many true even bits

The [closed-class compiler](Generation.md) asks whether a tree of allowed binary prefixes has an infinite path. Here an additional condition can discard limit paths. It leaves the odd positions available for arbitrary infinite data.

Let $P_j$ contain the infinite binary sequences $f$ such that the partial recursive program with index $j$ never halts on the standard encoding of any prefix of $f$. This includes the prefix of length zero. Put

$$Q_j=\{f\in P_j:\exists M\ \forall n\ge M,\quad f(2n)=0\}.$$

As a subset of Cantor space this is an effective countable union of closed sets. It need not be closed. For example, when no prefixes are forbidden it contains all the sequences starting with a finite run of ones followed by zeros, but omits the all-ones limit.

## Theorem

There is a total executable function [EvenCompiler.generate](EvenCompiler.lean) from a natural number $j$ to a width and a list of rows of label numbers. Use the empty word convention of the [base construction](Joint.md). In every dimension $d$ the generated code has the following exact interpretation.

| Open convex model | Equivalent condition |
| --- | --- |
| Ordinary | $d\ge 3$ and $Q_j\ne\varnothing$ |
| Effective by enumeration of rational open balls | $d\ge 3$ and some member of $Q_j$ is computable |
| Relative to an oracle $Y$ | $d\ge 3$ and $Y$ computes a member of $Q_j$ |

All three conclusions concern the same finite code. Whenever $Q_j$ is inhabited, the geometry conclusion of the original compiler holds too. In particular the forced fragmentation and crossing obstructions persist. The Lean declarations are `EvenCompiler.ordinary`, `EvenCompiler.realization_spectrum` and `EvenCompiler.forced_geometry`.

The function uses the earlier calibrated rational chart and the new [moving table](MovingTable.md). Its exponent $e$ is obtained by pairing $j$ with the padding computed from the moving margin. Thus $e\ge4$, the box covers the required margin, and the first unpaired coordinate of $e$ is $j$. The shape and the numerical edges of the table are computed from the input. No path, finite bound on the last mark, or oracle is supplied to this function.

## A mark recognized by a single tile

Use work registers $x_0,\ldots,x_{13}$ and four auxiliary registers. The [new mark](EvenMarks.lean) is true exactly when the tile has the following properties.

* The bit port and the addition port with arguments $(2,2,3,3)$ are true.
* The equality gauge identifies registers $0$ and $3$.
* Every work register except $0,2,3$ is zero and all auxiliary registers are zero.

The addition port has index 14 in the existing zero-based port list. Here its arguments name registers. The prefix machine forces genuine additions to be present on its active sheet, by induction on the second summand. For any $n$ take the position with row and lock both $e$, with $x_2=n$ and $x_0=x_3=n+n$, and all other registers zero. The extracted bit at $2n$, if true, forces a mark at this position. The address is strictly greater than $n$ because the prime for register $2$ occurs with exponent $n$. Thus a reachable orbit with no sufficiently late marks yields a path in $Q_j$.

This implication does not presume a unique arithmetic table in an arbitrary model. It uses only the forced positive facts. For the reverse direction choose the canonical arithmetic table. There the addition test is exact. Every mark is then one of the positions just described, and its bit is true. The row and lock have to equal $e$ because away from that intersection the canonical bit port is off.

## Controlling repeated coordinates

A wrinkle arises when passing from the coordinate grid to all positive integer addresses. The vector $x(m)$ of the twenty selected prime valuations does not determine $m$. Arbitrary extra prime factors would repeat even a single marked position infinitely often.

Write $A(x)=\prod_i p_i^{x_i}$, and let $B$ be the size of the prescribed initial segment. [Retain](FiniteCopies.lean) the canonical run only at addresses satisfying

$$m\le(B+1)A(x(m)).$$

Use the idle run elsewhere. The test is invariant under multiplication by any board prime, since the same factor occurs on the two sides. At address one it holds. Consequently every tested edge has both ends in a single run. The prescription through $B$ is unchanged. The test is primitive recursive and the idle run is computable, so it also preserves relative computability.

If the even bits are false from $M$ onward, each marked address is bounded by one of the finitely many numbers $(B+1)A(x_n)$ for $n<M$, where $x_n$ is the designated position for bit $2n$. This proves finiteness without knowing $M$ effectively.

## Assembling both directions

The idle tiling supplies an unmarked layout independent of the input. The hidden finite prescription is locally legal for $e\ge4$. Hence [local certification](RoofAtlas.lean) and numeric printing apply even for empty $Q_j$. Any geometric model yields a reachable run with the goal, the relative path and the tail condition [on one orbit](RoofReadout.lean). The marked positions force that path to belong to $Q_j$.

Conversely, take a path in $Q_j$, with its oracle if needed. Use the restricted canonical run and pass to the relay board. It is eventually clean. The [moving exterior theorem](MovingRoof.md) gives a simultaneous realization of the printed rows at some sufficiently large finite height. The extension preserves the initial segment, the reachable component and the relative presentation of the colors. Projection from higher dimensions and the usual relative open-ball construction give the desired models. The independent geometric obstruction rules out dimensions below three.

This result is a formal construction. The full table can be much too large to materialize. The small examples for the closed-class compiler do not run this new compiler.
