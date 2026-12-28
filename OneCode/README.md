# One exact convex code per input

[Mathematical proof draft](OneCode.md) · [Audit boundary](OneCode.md#9-audit-boundary) · [Checksums](SHA256SUMS)

This local research package studies computable many-one completeness for ordinary open convex recognition at level two and for computably enumerable open recognition at level three. The draft proposes both classifications in every fixed dimension at least three and with unrestricted dimension. **Neither full classification is an unconditional theorem of the enclosed Lean files.** The draft gives arguments for the remaining computability steps. It is intended for independent review.

## Formal results

| New module | Main statements | Verification records |
| --- | --- | --- |
| [CrossReadout](CrossReadout.lean) | Four projections, one finite bound, and one common exterior word for all slots | [Compiler](CrossReadout.log) · [Replay](CrossReadout.replay) |
| [FullImage](FullImage.lean) | One prescribed joint image including the slots, with a single realizing drawing on successful continuations | [Compiler](FullImage.log) · [Replay](FullImage.replay) |
| [ExactRequest](ExactRequest.lean) | Exact list serialization, geometric correctness and conditional computability for ordinary recognition | [Compiler](ExactRequest.log) · [Replay](ExactRequest.replay) |
| [LastTest](LastTest.lean) | Joint word membership via bounded tests, a fixed table and quantifiers over real parameters | [Compiler](LastTest.log) · [Replay](LastTest.replay) |
| [Graft](Graft.lean) | Fresh effective program row, computable finite colors and a prescribed joint image | [Compiler](Graft.log) · [Replay](Graft.replay) |
| [RigidRead](RigidRead.lean) | Uniqueness from doubling and approximation by finitely many sign observations | [Compiler](RigidRead.log) · [Replay](RigidRead.replay) |
| [Seven](Seven.lean) | Seven pairs of sign labels identify one common scale in a calibrated system | [Compiler](Seven.log) · [Replay](Seven.replay) |
| [TransferCE](TransferCE.lean) | Both directions of the effective reduction from stated chart, list, presentation and orbit assumptions | [Compiler](TransferCE.log) · [Replay](TransferCE.replay) |
| [DenseOrbit](DenseOrbit.lean) | Selection on affine slices and the conditional level-three classification from the explicit coordinate assumptions | [Compiler](DenseOrbit.log) · [Replay](DenseOrbit.replay) |

The ordinary endpoint is `ExactRequest.single`. Its machine requires decidable membership in the specified joint word set. `LastTest.decision` is an equivalence of propositions. It does not implement a real closed field decision procedure. For effective recognition inspect `DenseOrbit.Atlas`, `DenseOrbit.conditional` and `TransferCE.classification`. The normalized separator theorem `Seven.seven` is used in the paper argument for the coordinate assumptions. The Lean proof of the conditional theorem does not instantiate that argument.

## Verification

[Joint import check](ReviewOne.lean) · [Exact statements and axiom reports](ReviewOne.log)

The joint check imports the new results and the previously published boundary-trace theorem together. It prints the principal statements with their hypotheses and reports their axioms. It introduces no further theorems.

All nine new modules were compiled individually in Lean 4.33.1 on Windows with `-DwarningAsError=true`. The compiled modules were separately replayed with `leanchecker --verbose`, each with exit status zero relative to its imports. The printed axiom reports for the selected declarations list only `propext`, `Classical.choice` and `Quot.sound`. The checks used the existing local prerequisites and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. These results do not establish correspondence of every mathematical argument in the draft with a Lean declaration.

The 18 earlier Lean files are included verbatim from the [public baseline](https://github.com/holy-liu/open-convex-codes/tree/4505a768b014b423690c6ecb5d8839211a58d22c/UniversalTrace). See [third-party notices](third-party/NOTICE), [license](third-party/LICENSE) and the [Brouwer license](third-party/Brouwer-LICENSE). This work was developed with OpenAI Codex. No external checker verdict, endorsement or historical priority is claimed for these additions.

For reproduction in a fresh unpacked directory with Elan, Git and Python 3, run

```sh
python verify.py --hashes-only
lake update
lake exe cache get
lake env python verify.py
```

The final command compiles all sources in dependency order and replays each new module. Add `--compile-only` to skip replay. The local check used separate compiler invocations, followed by the package checksum pass. A second clean download and rebuild of all dependencies was not performed.
