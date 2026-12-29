# Strictly increasing primitive recursive embeddings for two recognition problems

The input to each recognition problem is a finite list presentation of a neural code. The empty word is implicit. Let $O_d$ and $E_d$ denote ordinary and effective open convex realizability in dimension $d$. Effective sets are enumerated by rational open balls. Write $p\sim q$ when the tables agree after discarding repeated rows, identifying labels with identical incidence and permuting the remaining labels. Width means the number of distinct incidence columns.

## The statement

For predicates $A,B$ on the natural numbers, the following conditions are equivalent.

1. $A$ is $\Sigma^0_2$, $B$ is $\Sigma^0_3$, and $B\subseteq A$.
2. There is a primitive recursive map $F$ to normalized tables of strictly increasing width, with primitive recursive recognition of $\{q:\exists n,\ q\sim F(n)\}$ and a total primitive recursive decoder $D$. For every $q\sim F(n)$, we have $D(q)=n$ and for every $d$

   $$O_d(q)\iff d\ge 3\ \land\ A(n),\qquad E_d(q)\iff d\ge 3\ \land\ B(n).$$

   Every realization of such a table also satisfies the geometric obstruction in `NeuralCode.Spectrum`.

See [JoinedFamily.unrestricted](PrimitivePair.lean). The two bits are represented by the same table. In particular, indices with the same pair of answers still give inequivalent tables. The result strengthens the computable classification in `NeuralCode.simultaneous_classification`. It uses tables outside the [recoverable compiler family](GeometricFamily.md) when necessary.

## Why the positive construction is primitive recursive

Fix a $\Sigma^0_2$ predicate $A$. The multiple-row construction supplies a machine plan, a rational chart, histories, padding and a finite exterior predicate. With these fixed, the required slot count, guessed colors and radius depend primitive recursively on $n$. The number of terms in the real tests can itself depend on $n$.

[VariableTests](VariableTests.lean) proves closure under conjunction of a variable finite list of tests by primitive recursion. This handles all bounded comparisons of chords, tangents, colors and slots. [PrimitiveWords](PrimitiveWords.lean) compiles the membership of a candidate word into an unboundedness question about a real formula. The formula varies primitive recursively with the job. The earlier primitive recursive decision procedure for these questions and the bounded enumeration of candidate words give [BoundedField.ordinary_positive](PositiveReduction.lean). Its output $G(n)$ has the following properties.

- If $A(n)$ holds, $G(n)$ admits effective realizations in every dimension at least three.
- If $G(n)$ has any ordinary realization, then $A(n)$ holds.

The fixed choices in this argument are existential. This theorem proves existence of a primitive recursive map for each pair. It supplies no general numerical procedure for extracting those choices from a formula for $A$. The [executable forbidden-prefix compiler](Generation.md) has a different input specification.

## Width survives the join

Apply the [universal family construction](GeometricFamily.md) to $z\mapsto B(\pi_1 z)$, with $\pi_1$ the first projection for the natural-number pairing. It gives normalized $H(z)$ of strictly increasing width, ordinarily realizable in all dimensions at least three and effectively realizable there exactly when $B(\pi_1 z)$ holds. The dimension and geometric obstructions come from this factor.

Let $|p|$ be the declared label count before reducing a table. Use the recursion

$$t_0=0,\quad a_n=\langle n,t_n\rangle,\quad t_{n+1}=|G(n)|+|H(a_n)|+1.$$

Define $F(n)$ by joining $G(n)$ and $H(a_n)$ on disjoint labels and then reducing the result. In the right block any two distinct columns were distinguished by a row. Its translate is still present in the joined table. Thus all the right columns remain distinct after reduction. Since $H$ is normalized and strictly increasing in width, we have

$$\operatorname{width} F(n+1)\ \ge\ |H(a_{n+1})|\ \ge\ a_{n+1}\ \ge\ t_{n+1}\ >\ \operatorname{width} F(n).$$

The address depends on the previous **unreduced** size. This avoids having to estimate possible coincidences of columns across blocks. The recursion is primitive recursive. Strict growth bounds the search for an original index by the width of the proposed table. The equivalence test is primitive recursive, so the range up to equivalence and the decoder have the asserted complexity.

Projection of a realization to each factor gives necessity. For sufficiency combine the two realizations in disjoint regions. In the effective case the assumption $B\subseteq A$ supplies the left realization. The right factor forces the geometric obstruction. It passes through reduction and equivalent presentations by factorization of realizations and projection along a section of the label quotient. The converse follows from the earlier computable upper bounds. The full join argument is in [PrimitivePair](PrimitivePair.lean).

## Uniform dimension input

[RecognitionMode.simultaneous](RecognitionMode.lean) applies the result to the two recognition questions themselves. Mode $0$ allows any dimension. Mode $d+1$ asks about dimension $d$. For the unrestricted mode, include the dimension in the first existential witness of the arithmetic test. For a fixed dimension, ignore that witness component. This gives the same two upper bounds uniformly in the mode, including low input dimensions.

Encode the question $(s,p)$ by $1+\operatorname{encode}(s,p)$. Its output has width strictly greater than $\operatorname{encode}(p)$. From any equivalent presentation one can recover both $s$ and the **original list** $p$, including syntactic redundancies. In every target dimension at least three the two answers are precisely those to the input question. The strict numerical increase is useful for constructing bounded inverse searches.
