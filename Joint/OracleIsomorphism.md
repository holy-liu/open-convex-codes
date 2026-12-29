# Reversible changes of dimension that preserve every oracle answer

## The theorem

A mode $s=0$ permits any finite dimension. Mode $s=d+1$ fixes dimension $d$. Call a mode high when it is zero or at least four. A task consists of the mode and one finite code.

For any two high modes there is a **bijection of literal finite presentations** under which an input and its image have identical ordinary and effective answers and exactly the same set of oracles capable of enumerating a realization. There is one primitive recursive transformation $T_{s,t}(p)$ of all three inputs. It satisfies

$$T_{s,s}(p)=p,\qquad T_{t,u}(T_{s,t}(p))=T_{s,u}(p),
\qquad T_{t,s}(T_{s,t}(p))=p.$$

The same result holds between the incidence classes in any two high modes, or between literal lists and incidence classes. For the latter convention identify codes after merging duplicate rows and identical columns and relabeling. The equivalences on the quotient have a common primitive recursive implementation on representatives.

See [SpectrumIso](SpectrumIso.lean), in particular `ModeChange.oracle_isomorphisms` and `ModeChange.literal_oracle_isomorphisms`. All oracles are preserved by the **same** map. The statement concerns decision problems on finite presentations. It asserts no correspondence between individual geometric realizations. It is an existence theorem for primitive recursive functions, with the fixed program for the [reverse indexing theorem](RealizationSpectra.md) chosen in the proof.

## Building a reversible injection

The reverse indexing theorem fixes a strictly increasing primitive recursive list of program numbers for effective unions of closed classes. Each entry describes one task. We need to turn these indices into codes that retain their identity even after quotienting. Reversibility on literal lists alone would not suffice for this step.

[DistinctUnion](DistinctUnion.lean) adapts the earlier [column counting argument](Recovery.md) to the half-space whose height moves. In the local description at a common height the slots depend only on the point of the three-dimensional chart. The machine run and height may change the main observations. Each printed word comes from some chart point, and every chart point is covered by at least one word. Two slots therefore agree on the printed table exactly when their indicator functions agree on the chart. This works even on negative instances.

Let $H_e$ count distinct slot functions through level $e$ and let $K$ be a fixed bound for the number of main columns. The reduced width $w_e$ lies between $H_e$ and $H_e+K$. The [slot growth bound](SlotGrowth.lean) gives

$$H_a+b\le H_b+a+18\qquad(a\le b).$$

We use the [spaced pairing](RecoverableCompiler.lean) of an index $j$ with an offset plus $j$. It retains $j$ as the first component, satisfies the required padding bound and skips more than $K+18$ levels between successive arguments. Consequently the reduced widths increase strictly. The preceding translation of countable unions to the eventual condition is also strictly increasing. We obtain a primitive recursive normalized family with primitive recursive image test and inverse on its image. The inverse searches only up to the observed reduced width.

For the transformation of tasks, the input is encoded by pairing the mode and the original presentation and then adding one. Thus the reduced width of the output exceeds the numeric encoding of the original presentation. This strict increase survives the change of representative. Composing gives `SpectrumIndex.reversible`. Its target has no realization below dimension three and gives exactly the source answers in every higher dimension, starting at three.

## Passing from injections to bijections

Use the two injections, one in each direction. On the disjoint union of the two presentation spaces the resulting alternating chains have no infinite backward path, since the numeric encoding decreases on a backward step. Bounded reverse traversal finds the initial vertex of a chain. Alternating the choice of edges from that vertex pairs each element with a unique element on the other side. [The earlier construction](Isomorphism.md) proves primitive recursiveness, the inverse laws and coherence by composing through the unrestricted literal mode.

For each oracle, passing to an incidence quotient preserves realizability. One can choose a representative for each of finitely many columns in the forward direction and repeat a name in the reverse direction. Every forward edge preserves the oracle answer by the new recoverable transformation. Every backward edge has the same property by symmetry. The choice of matching uses only the finite presentations, so it works simultaneously for all oracles. Passing through the common mode also preserves each answer. This proves the asserted coherent bijections.
