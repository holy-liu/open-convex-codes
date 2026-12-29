# Recovering a forbidden-prefix index from the number of different columns

Research draft · 30 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Growth estimate](SlotGrowth.lean) · [Reduction and inverse](RecoverableCompiler.lean) · [Recognition and invariance](OrbitRecognition.lean) · [Coordinate witnesses](SlotWindow.md)

## Main result

Use the [forbidden-prefix convention](Generation.md) for the closed class $P_j$. Write $p\sim q$ if after identifying labels with identical incidence columns their exact codebooks agree up to bijective relabeling. This ignores the order and repetitions of rows, repetitions within a row, and repetitions of columns. All tables use the implicit empty word.

**Theorem.** There are primitive recursive functions $D$ and $R$ from indices to finite codes and from finite codes to indices, respectively, with these properties.

1. $D(j)$ is normalized and meets the full specification `ExactBoard.Correct j`. In dimension $d\ge3$, ordinary realization is equivalent to nonemptiness of $P_j$, and an oracle permits a realization exactly when it computes a member. Dimensions below three are excluded. For nonempty classes every realization has the additional geometric obstructions.
2. The number $c(D(j))$ of distinct incidence columns is strictly increasing with $j$. The value $R(p)$ depends only on $c(p)$. If $p\sim D(j)$, then $R(p)=j$. This applies to every input index, including those of empty classes.
3. The predicate $p\in\mathcal O$ defined by $\exists j\, (p\sim D(j))$ is primitive recursive. For every such $p$, the entire specification holds for $p$ with index $R(p)$.
4. For fixed constants $A,B,C$, put $N=(B+j)^2+j+1$. Each $D(j)$ has an identity submatrix of order $N$, at most $A+12N$ distinct columns and at most $CN$ distinct nonempty rows.

Here $D$ is `ExactCompiler.distinct` and $R$ is `ExactCompiler.recover`. The main declarations are `retrievable`, `inOrbit_pr`, `orbit_correct` and `distinct_size`. The construction retains information about the **presentation** of a closed class. Two indices of exactly the same class still give distinct reduced tables.

## 1. The slot functions

For a row number $e$, forget the main part of the atlas and consider the set $H_e$ of Boolean functions on the clipped chart obtained by observing a single bit of a single slot at one point. There are $e+1$ positions with twelve possible bits each. Crucially, the value of a slot bit depends on the point and on its position, and is independent of the local run used at that point. Hence $H_a\subseteq H_b$ whenever $a\le b$.

For every qualifying row $e$, equality of slot columns on the actual codebook is precisely equality as functions on the chart. In one direction, at every point some word of the atlas is available by coverage. In the other direction, every abstract word is read at a point, and soundness and fullness identify the abstract and physical incidences. The empty word has no effect on equality of columns. If $c_e$ counts all columns after incidence reduction and $K$ bounds the number of main labels, we have

$$
 |H_e|\le c_e\le |H_e|+K.
$$

The atlas need only have local coverage. The available local runs may change with the row or with the point. This is the reason the argument also applies on inputs that have no global realization.

## 2. An additive bound on old and new coincidences

Let $a\le b$. Take $L=\max(0,b-a-6)$ new base probes at positions $a+7,\ldots,b$. By the [integer parabola witnesses](SlotWindow.md), there is a chart point $x_i$ at each of these positions at which the unshifted base functions have the incidence pattern of the corresponding singleton. Thus the $L$ new functions are pairwise different even upon restriction to the points $x_i$.

At $x_i$, all positions $m\le a$ have the default slot word. To see this, let $n=a+7+i$ be its address exponent. If an early position $m$ differs from the default, the seven-position window forces all positions from $n$ on to be default. Yet the base bit is one at $n$ and zero at $n+1$ at this same point. Both positions exist as chart functions even when $n=b$.

It follows that on this set of points, every old function is one of the twelve default bit functions. Since restriction is injective on the new functions, at most twelve of them can belong to $H_a$. Counting the union gives

$$
 |H_a|+b\le |H_b|+a+18.
$$

The loss of eighteen consists of six omitted positions and at most twelve coincidences. We do not claim this loss is optimal. The proof is [SlotCount.more](SlotGrowth.lean).

## 3. Spacing the rows

Write $M$ for the geometric box bound, and $b_0$ for the usual padding coordinate `extra M`. Take $K$ to be the full physical label count at row zero. The surjectivity of the label catalog shows this bounds the number of abstract main labels. Set $B=b_0+K+19$ and use

$$
 e_j=\operatorname{pair}(j,B+j)=(B+j)^2+j.
$$

This choice preserves the first decoded coordinate and all requirements on the radius. Whenever $i<j$, $e_i+K+18<e_j$. Combining the previous inequalities,

$$
 c_{e_i}\le |H_{e_i}|+K < |H_{e_j}|\le c_{e_j}.
$$

Print the ordinary full table at that row and apply incidence reduction. The proofs of [primitive recursion](Primitive.md) and [correctness](Generation.md) work for this new row. The proof of the [two-sided bounds](SlotWindow.md) also applies with $e=e_j$. Only the padding changes. No unrelated marker components are added to the code.

## 4. A bounded inverse and recognition

Strict increase on the naturals gives $j\le c(D(j))$. For $m=c(p)$ run a bounded greatest-witness search through $0,\ldots,m$ for $c(D(j))=m$. Use the default zero of the bounded search when it fails. The result is a total primitive recursive function $R$, and for a table of the indicated width there is exactly one successful index. Width alone cannot certify that a table belongs to the class.

For the extra check, reduce both presentations and compare $p$ with $D(R(p))$. For $u$ and $v$ labels enumerate the lists of length $u$ with entries less than $v$. This is primitive recursion by successive prepending. Require surjectivity and test equality of the sets of codewords under preimage in both directions. Every actual label map occurs in this search by the list of its values. On reduced presentations such a surjection is injective, since an identified pair would have identical incidence. This also proves that equivalent tables have equal reduced width. The procedure decides $\mathcal O$ and the selected index is unique.

Finally an exact surjective relabeling preserves every realization spectrum. To check the geometric clauses when duplicating labels, take preimages of the two incomparable atom labels. Incomparability is reflected by surjectivity, and the corresponding point sets are unchanged. A crossing of two labels lifts using a section of the label map. The converse direction was proved in [PreserveIncidence](PreserveIncidence.lean). Applying these facts to the reductions and bijection transfers the full specification to every recognized presentation.

This is a recognition algorithm for the **image up to incidence equivalence**. It does not decide convex realizability on that image. The constants are very large, and this bounded-search inverse is intended as a computability result.
