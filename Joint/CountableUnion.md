# One neural code for a uniformly effective countable union of closed sets

## Input and output

Give a single natural number $j$. Interpret it as a partial program $c$ using Mathlib's numbering. Write $\langle k,m\rangle$ for the standard pairing function. For each natural number $k$, let

$$P_{j,k}=\{g\in 2^{\mathbb N}:\forall n,\quad
c(\langle k,\operatorname{encode}(g\upharpoonright n)\rangle)\uparrow\},
\qquad U_j=\bigcup_k P_{j,k}.$$

A halt forbids the finite prefix in the selected column. The forbidden lists need no syntactic coherence. We include the empty prefix. Thus a halt on $(k,0)$ under pairing eliminates the entire column. This represents arbitrary effective $F_\sigma$ sets in Cantor space by their uniformly effectively closed pieces.

[UnionCompiler.generate](UnionCompiler.lean) produces **one** finite open convex neural code from $j$. There are no auxiliary input constants. Labels are numbered from zero to one less than the emitted width. A row indicates exactly the active labels, and the empty row is implicit.

**Theorem.** For every $j$, every dimension $d$ and every total oracle $Y$ the following equivalences hold for this same table.

| Model | Condition |
| --- | --- |
| Ordinary | $d\ge3$ and $U_j$ is nonempty |
| Effective | $d\ge3$ and $U_j$ contains a computable member |
| Relative to $Y$ | $d\ge3$ and $Y$ computes a member of $U_j$ |

Here relative presentation means one program enumerating rational open balls tagged by their label, using $Y$. The theorem only asks for existence. No oracle procedure for finding a successful column from $j$ is assumed. In the nonempty case the same fragmentation and crossing conclusions hold as for the [earlier compiler](Generation.md).

The [primitive recursion theorem](PrimitiveUnion.lean) applies to the ordered literal list, including multiplicity. It covers both this construction and the [even-bit compiler](EvenTail.md). It does not imply a practical size bound.

## A finite program transformation

Let $f$ be an auxiliary binary sequence. Require that all but finitely many even bits of $f$ vanish. Let $k$ be the least integer such that $f(2k)=0$. Define

$$g(i)=f(2k+2i+1).$$

The [reader](ColumnReader.lean) operates on a finite input word, before any assumption about a path. It skips pairs whose first bit is true, counting the pairs. If the word ends before a false even bit appears, the transformed program diverges. This includes the case of a last unpaired true bit. Otherwise it keeps the false bit as a delimiter, extracts positions $1,3,5,\ldots$ relative to the delimiter, and passes the pair consisting of the count and the encoding of the extracted list to $c$.

The syntax is explicit. [CodeBuilder](CodeBuilder.lean) constructs program fragments for pairing, composition, predecessor, branching and iteration, each bundled with its evaluation theorem. The list code of a nonempty list is one plus the pair of its head and the code of its tail. Thus one can read the two fields with predecessor and the projections, and iterate at most the original list code many steps. Collecting alternate letters in reverse and reversing again gives exactly the requested subsequence. A partial guard suppresses the continuation when no delimiter was found.

[ColumnPrefixes](ColumnPrefixes.lean) proves the following precise behavior. For an infinite $f$ with first false even bit at $2k$, the input prefixes through length $2k$ never lead to a halt. At length $2k+r+1$ the transformed program returns exactly the partial result of $c$ on column $k$ and the prefix of $g$ of length $\lfloor(r+1)/2\rfloor$. In particular, $r=0$ tests the empty prefix and $r=2n$ tests length $n$. This gives both implications, even if a column forbids a short prefix without forbidding any of its extensions.

## Equality of the oracle conditions

For every admissible auxiliary path the selected column and the projected path give a member of $U_j$. In the other direction, given $g\in P_{j,k}$, put ones in positions strictly below $2k$, zeros in the even positions from $2k$ onward, and $g$ in the odd positions following the delimiter. The resulting sequence meets the tail condition and projects back to $g$. These operations preserve computability in $Y$. Their proofs use the positive presentation of Boolean functions in [UnionCompiler](UnionCompiler.lean).

The upper and lower geometric implications now follow from the [eventual even-bit theorem](EvenCompiler.lean). No join of infinitely many codes occurs. The transformation of program indices is strictly increasing. If $r$ denotes the code number of the fixed reader, its exact index formula is $4\langle j,r\rangle+6$.

## Why the numeric output is primitive recursive

Fix a complete pattern of measured signs and of the two temporary half-space bits. In the interior, both the addresses and box size vary with the input. We need the truth value of eventual feasibility in the height parameter. By the one-variable tail calculation this feasibility stabilizes. Unboundedly many real heights give the same test. Indeed, with a spatial witness held fixed, a nonnegative real height between two integer heights has the same half-space bit as at one of the endpoints. All other readings at this point stay fixed. Thus unbounded real witnesses imply unbounded integer witnesses, and conversely.

[PrimitiveMotion](PrimitiveMotion.lean) therefore reduces the variable tests to unboundedness of a primitive recursively generated real formula. It then changes just the recorded half-space label in the earlier ordered row computation. In both active exterior cases the template scans depend only on fixed data, while the number of slots varies. [PrimitiveUnion](PrimitiveUnion.lean) combines the ordered scans, the exponent calculation and the program translation. The full literal table grows too quickly for routine expansion. All correctness claims concern the mathematical output of a terminating Lean definition.
