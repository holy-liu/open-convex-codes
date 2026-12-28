# Open convex neural codes are undecidable from dimension three on

**Research manuscript for review, 28 December 2026.** The claims and proofs are in [OpenConvexCodes.pdf](OpenConvexCodes.pdf). [Undecidability.md](Undecidability.md) is a plain-text mathematical version with the same argument. The PDF is typeset in [Typst](OpenConvexCodes.typ) 0.15.2.

## What the argument proves if correct

- For finite codes given by explicit lists of exact words and containing the empty word, open convex realizability has no decision algorithm. Neither the positive class nor its complement is computably enumerable. This holds in any fixed dimension at least three and with no dimension specified.
- A single three-dimensional open convex code is specified by real membership predicates. No open convex realization in any finite dimension can have all its sets definable in an o-minimal expansion of the real field. In particular the obstruction excludes semialgebraic realizations.
- Recognition is $\Sigma^0_2$-complete for computable many-one reductions in every fixed dimension at least four and with the dimension unrestricted. In dimension three the lower bound here uses a disjunctive truth-table reduction. Closed realizations are outside this result.
- The oracle power sufficient to present every realizable code by enumerations of rational open boxes is exactly the power of computing paths in all infinite computable binary trees. Some open convex codes admit no computably enumerable open realization at all. Recognition with this effectiveness requirement is $\Sigma^0_3$-complete in unrestricted dimension and in each fixed dimension at least four. This remains hard under the promise of minimum ordinary dimension four.

## Reading and checking

Page 2 explains how finite requirements on words are converted to a finite list of ordinary inputs. Pages 3–6 extract the arithmetic in an arbitrary realization. The proof of the six-line fact on pages 22–23 is part of that argument. The selection of common lifts on page 4 and the ensuing equality in the entire ambient space on page 5 are important. Merely observing equality after projection would leave a gap.

Pages 7–8 construct a bounded realization from any valid tiling. All implications are checked on real points, including the boundaries. Page 9 gives two machine constructions. The condition imposed at the limiting ray is needed to show non-enumerability of the *negative* class. Page 10 gives the alternating example.

Pages 11–12 prove the arithmetical upper bound by a quantitative convex covering lemma and finite linear tests. Pages 13–16 give a many-one reduction. Positive intersections can be computed for the modified source even when the time of the last mark is unknown. Two new labels then let one produce an exact code. The chamber conditions in the first ten pages and the modified source have the same implication rules. Page 15 makes two changes to the model used for the positive direction only.

Pages 17–19 encode the choice of a path among computable trees and justify extraction relative to an oracle. Pages 20–21 prove two consequences for effective realizations. Section numbers in the Markdown file differ slightly from those of the typeset version. The theorem numbers agree.

Run from this directory with Python 3.10 or newer, without optimization. No third-party package is used for these checks.

```sh
python -B audit.py
python -B flip_model.py 6 36 1 0
python -B compile_spec.py flip.json
```

- [compile_spec.py](compile_spec.py) takes an alphabet numbered from zero, lists of allowed ordered pairs for shifts 2 and 3, allowed origin symbols and symbols required to occur finitely often. As in the manuscript, include an isolated spare, outside the last two sets, with loops for both shifts. The optional second filename receives the generated JSON. The supplied [flip.json](flip.json) uses symbol 2 as the spare.
- In [flip_spec.json](flip_spec.json) the label IDs are one-based indices into `names`. Each signed integer clause is a disjunction, with negative integers meaning absent labels. A pencil contains six pairs of IDs and an allowed list of six signs in domain D. The sign of a pair is membership of the first minus membership of the second. For each witness the first list is a required subset of some word, and the second list supplies an integer representative of a source point. Codes must contain the empty word. See `accepts` for these tests.
- [flip_model.py](flip_model.py) is the exact rational evaluator of the source predicates. It takes four integer or fraction coordinates with positive chart denominator. It uses the open chart cube of radius 2903 and the rule for spare indices on page 7. The *mathematical code* uses all real points of the chart. The specification, sample points and witness words are three different objects.
- [audit.py](audit.py) reconstructs the JSON, checks exact ranks, six-line signs, the projective construction, the prescribed witnesses and finite boundary tests. Witness words provide a finite consistency check. No enumeration of the exact code by sampling is claimed.
