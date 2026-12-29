# One primitive recursive isomorphism scheme for two recognition predicates

## What the bijection does

On each finite neural code table there are two questions. Does it have an open convex realization? Does it have one for which the sets can be enumerated by rational open balls? Ask the two questions in a fixed dimension $d\ge 3$, or allow any dimension. In each case one can work with literal list presentations or with classes of tables modulo incidence equivalence. This equivalence removes duplicate rows, identifies equal incidence columns and allows relabeling. The empty word is implicit.

**Theorem.** For any two of these choices there is a bijection preserving both answers. A single primitive recursive function on representatives implements all the bijections, including their inverses. The maps compose coherently. For literal lists their composites are equal as lists.

More precisely, let $a=(i,s)$, where $i$ indicates the convention and $s$ is zero for an unrestricted question or $d+1$ for dimension $d$. Let $N_a$ be identity for literal lists and a fixed canonical form for classes. There is a primitive recursive function $T(a,b,p)$ with

$$
\begin{aligned}
T(a,a,p)&=N_a(p),\\
T(b,c,T(a,b,p))&=T(a,c,p),\\
T(a,b,p)=T(a,b,q)&\iff N_a(p)=N_a(q),\\
N_b(T(a,b,p))&=T(a,b,p).
\end{aligned}
$$

For the modes above, $p$ at $a$ and $T(a,b,p)$ at $b$ have the same ordinary and effective answers. The algebraic identities hold even if the mode parameters represent dimensions zero, one or two. No recognition equivalence is asserted for those low modes.

See [ModeChange.coherent](CoherentRecognition.lean), [ModeChange.realization_isomorphisms and ModeChange.literal_isomorphisms](RecognitionIso.lean). For example, the three-dimensional problem and the problem with no dimension bound are related by a permutation of literal inputs with a primitive recursive inverse. The permutation carries the ordinarily realizable, effectively realizable and ordinary-only sets to their counterparts in the other problem. It changes the table. It need not preserve the rest of the realization spectrum of the original code.

## Canonical representatives

Write $|p|$ for the natural-number encoding of the whole literal table, including the label count and rows. Search among all numbers up to $|p|$ for the least number whose parsed table is incidence equivalent to $p$. This search is nonempty because parsing $|p|$ returns $p$. The search result is minimal even among unbounded candidates, so equal classes give the same number. Now reduce the parsed table to remove redundancies. [CodeCanonical](CodeCanonical.lean) verifies primitive recursiveness, idempotence, normalization and equality exactly on the intended classes. A valid representative for a given convention is a fixed point of its $N$.

## Why the backward walk is bounded

The [expanding embedding](PrimitivePair.md) gives an injection from each side to the other. For settings $a,b$, send a valid $p$ to the code for the question $(s_a,p)$, then apply $N_b$. Write $P_{ab}$ for this map. The decoder still recovers the original list, since the embedding is decodable even up to equivalence. Hence a primitive recursive function $D_a$ satisfies

$$D_a(P_{ab}(p))=p.$$

The width of the code before applying $N_b$ is strictly greater than $|p|$. Width is invariant under canonicalization. It is bounded by the declared label count, which is bounded by the list encoding. Thus $|P_{ab}(p)|>|p|$. Each such edge preserves the two answers for the indicated modes.

Take disjoint copies of the two sides, even when the settings agree. Each vertex has one outgoing edge and at most one incoming edge. A vertex $p$ on side $a$ has a predecessor precisely when $P_{ba}(D_b(p))=p$. A successful backward step strictly decreases the numerical encoding. No unbounded search is required.

## Choosing adjacent pairs

[AlternatingChain](AlternatingChain.lean) uses a two-step retreat. If both immediate predecessors exist, go back two edges. Otherwise stay put. Iterating this rule $|p|$ times suffices to reach a fixed point on the same side. Record a bit $R(p)$ saying that this fixed point has a predecessor. It distinguishes odd from even distance from the start of the chain.

Here is the step of the proof that ensures the construction gives a bijection. If $p$ has no predecessor, then $R(p)$ is false and $R(P_{ab}(p))$ is true. Otherwise write $p=P_{ba}(q)$. The two-step retreat of $P_{ab}(p)$ reaches $q$. Its bit therefore equals $R(q)$. By induction on $|p|$, the bit at $p$ is the opposite of the bit at $q$. This proves that every edge reverses the bit. Also, a true bit at $p$ guarantees an immediate predecessor at $p$.

When the bit is false take the outgoing edge. When it is true take the incoming edge backward. The adjacent vertex always returns along the same edge. The decoder, predecessor test and bounded iteration are primitive recursive uniformly in the two modes. [InvertRecognition](InvertRecognition.lean) verifies both the inverse identity and the preservation of the two answers.

## Coherence

Independent matchings for every pair of settings need not compose. Choose the unrestricted literal setting $o$ once. First apply $N_a$, then the matching from $a$ to $o$, then the matching from $o$ to $b$. Two consecutive changes cancel the intermediate trips between $o$ and $b$, which gives the composition law. The two Boolean convention parameters are handled by a finite case distinction. [RecognitionIso](RecognitionIso.lean) descends the resulting maps to actual quotient spaces and proves that the ordered pair of answers is preserved.

This is an existence theorem about primitive recursive maps. It inherits the fixed choices of the [ordinary positive construction](PositiveReduction.lean). A direct practical implementation or a bound on running time comparable with the input length does not follow from the proof.
