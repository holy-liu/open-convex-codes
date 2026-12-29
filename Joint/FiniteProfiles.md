# Nine closed classes for an outer recursion

A short proof and an application to the [neural code compiler](Generation.md)

## 1. The statement depends on the encoding

A program forbids a finite binary word when it halts on its code. The empty word is included. Write $P_c$ for the class of streams none of whose prefixes is forbidden, and $F(n)$ for divergence of $c$ at $n$. We use Mathlib's `Nat.Partrec.Code`, its `Nat.pair` function $\pi$, and the standard list encoding $e$.

$$
\pi(i,j)=\begin{cases}j^2+i&i<j,\\i^2+i+j&i\ge j,\end{cases}
\qquad e(\epsilon)=0,\qquad e(bw)=1+\pi(b,e(w)).
$$

We identify false and true with 0 and 1. Write $[w]$ for the cylinder of streams beginning with $w$.

**Theorem 1.** If the outermost constructor of $c$ is `prec`, its two arguments may be arbitrary partial programs. Exactly nine distinct classes $P_c$ occur. They consist of the empty class and the following eight choices.

* Start with $[01]$.
* Include or omit $[00]$ independently.
* For some $k \in \{0,1,2,3\}$, add the first $k$ cylinders in the ordered list $[101], [11], [100]$.

In particular every nonempty class has the same computable member $01111\ldots$. The upper bound holds more generally whenever the halting domain is downward closed in the second coordinate of $\pi$. The conclusion concerns path sets. The finite allowed-word predicates determining the very same path set can be different.

**Proof.** Downward closure is equivalent to the following propagation of divergence.

$$
F(\pi(i,r))\ \land\ r\le s \implies F(\pi(i,s)).
$$

Each outer recursion has this property since computation of a successor requires a value at the previous stage. Pairing two programs with the property preserves it by intersection of their domains.

First, $P_c$ is nonempty precisely when $F(0)$ and $F(10)$ hold, where the arguments are decimal integers. The first condition tests the empty word. Any path through $[00]$, $[01]$ or $[1]$ respectively supplies divergence at $2=\pi(1,0)$, $10=\pi(1,3)$ or $3=\pi(1,1)$. Each implies $F(10)$. For the converse, all streams in $[01]$ pass the tests. The first bit has code $1=\pi(0,1)$. Subsequent prefixes have the form $0w$ with $e(w)\ge 3$, so their codes are $\pi(1,e(w))$. Here we used strict growth of the code as a prefix is extended.

Next, for $q=e(w)\ge2$, the code of $0w$ is $\pi(1,q)$. The code of $1w$ is $\pi(2,q)$ if $q\ge3$ and $\pi(2,0)$ if $q=2$. Every two-bit tail already has code at least 2. Thus a stream passing all tests up to length three passes every later test by propagation, including the exceptional transition from $q=2$.

Assume $F(0)$ and $F(10)$. Evaluating these first tests gives the table below. Each row describes the entire indicated cylinder.

| Cylinder | Additional necessary and sufficient condition |
|---|---|
| $[01]$ | None |
| $[00]$ | $F(2)$ |
| $[101]$ | $F(3)$ and $F(102)$ |
| $[11]$ | $F(3)$ and $F(11)$ |
| $[100]$ | $F(3)$ and $F(6)$ |

Indeed the last three tests in the second column use $102=\pi(2,10)$, $11=\pi(2,3)$ and $6=\pi(2,0)$. Their divergence conditions satisfy $F(6)\Rightarrow F(11)\Rightarrow F(102)$. This proves the upper bound. The eight nonempty profiles are distinct because the five displayed cylinders are disjoint and nonempty.

For sharpness, any primitive recursive sequence of lengths $L_i$ can serve as the exact halting domain of an outer recursion in the form $r<L_i$ on input $\pi(i,r)$. Choose a base program defined precisely when $0<L_i$ and a step program defined at $\pi(i,\pi(j,t))$ precisely when $j+1<L_i$, independently of $t$. Both domains have programs by partial recursive restriction of a constant. Induction proves the assertion about the domain. Set $L_0=0$, take $L_1=0$ to include $[00]$ and $L_1=1$ to omit it, and use the following common length at every $i\ge2$.

| $k$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $L_2$ | 11 | 4 | 1 | 0 |

Substitution into the table realizes all eight choices. Setting all lengths to one forbids the empty word, giving the ninth class. $\square$

The formal proofs are [prec_down, inhabited_iff and three](PrefixGeometry.lean), [form, classify, realize and nine](NineClasses.lean). The two exact nonemptiness conditions involve divergence. The count of path sets supplies no general decision procedure for these conditions.

## 2. A checked short path through the compiler

The classifier suggests a sufficient certificate for positive instances. For `prec f h` it suffices to know that $f(0)$ diverges, and either $f(1)$ diverges or $h$ diverges everywhere. These conditions give $F(0)$ and $F(\pi(1,3))$ by the base and step equations. The witness from Theorem 1 is primitive recursive and hence computable relative to every oracle.

The actual procedure uses three sound ways to certify divergence.

1. [QuietPrograms](QuietPrograms.lean) assigns two Boolean flags to every program by recursion on its syntax. An evaluation forces the first bit to be true, and an evaluation returning zero forces the second bit to be true. In particular search for a zero of a program whose second bit is false diverges everywhere.
2. A zero search for the first projection on $\pi(i,j)$ is impossible if $i>0$. For the second projection it is impossible if $j>0$, since the tested values are $j,j+1,\ldots$.
3. For a composition, a bounded evaluation can supply the value of the inner program. Apply the preceding projection test to the outer program at that value. When no value has been obtained, the default 0 fails both positive-coordinate tests.

The proofs of these checks and of their primitive recursiveness are in [SearchCertificates](SearchCertificates.lean). The supplementary negative certificate tests all branches at finite depth with the same finite evaluation budget. Failure of this frontier rules out every infinite branch. [UniformStage](UniformStage.lean) proves primitive recursiveness of the depth-first routine via an equivalent breadth-first iteration.

The lightweight [attempt](SmallCore.lean) first tries the positive recursion test, then the everywhere-divergent test, then the failed frontier. A certified positive result prints all proper subsets of four labels. A certified negative result prints two words on three labels. The empty word is implicit in either codebook. The remaining output, JSON `null`, records an inconclusive test. The [preview_verified theorem](ProperInput.lean) identifies a returned code with the output of `compile` at that budget, with the prescribed ordinary, effective and oracle spectra. An inconclusive preview means `compile` uses the unshortened `generate` construction. In particular, a successful finite frontier alone never justifies a positive answer.

## 3. A proper nonempty example

In the pinned encoding, index $9369769$ has syntax

```text
prec (comp (rfind' right) succ) (rfind' succ)
```

The step program never halts. The base diverges at 0 and 2 because the successor values 1 and 3 both have positive right coordinate. At 1 it returns zero, since $2=\pi(1,0)$. Thus $F(0)$ and $F(10)$ hold, $F(2)$ fails, and the three right-hand cylinders all occur. The exact class is the complement of $[00]$. See [index_value, certified_example and example_exact](ProperInput.lean).

The [six example calls](QuickCode.log) include budgets 0 and 4 on this same input. At 0 the preview is inconclusive. At 4 the bounded inner evaluation has enough fuel to prove the positive certificate and return a four-label code. This makes the example a test of actual partial evaluation on a proper class, beyond detecting a program which forbids nothing.

The [generation theorem](Generation.md) handles arbitrary programs. The precise nine-class count, and the specific integer $9369769$, apply only to the indicated representation.
