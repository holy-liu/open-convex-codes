# Verification record

28 December 2026. All seven sources compiled with Lean 4.33.1. Each compiled module was then replayed in its own leanchecker invocation. The table records observed exit codes, linked to the original logs. The compiler treated warnings as errors on the six project files. The third-party simplex file used the default warning settings and its log contains no warnings.

| Module | Lean | leanchecker |
|---|---|---|
| [Three](Three.lean) | [0](Three.log) | [0](Three.replay) |
| [Hierarchy](Hierarchy.lean) | [0](Hierarchy.log) | [0](Hierarchy.replay) |
| [SimplexFixedPoint](SimplexFixedPoint.lean) | [0](Fix2.log) | [0](Fix.replay) |
| [Cover](Cover.lean) | [0](Cover.log) | [0](Cover.replay) |
| [Tables](Tables.lean) | [0](Tables.log) | [0](Tables.replay) |
| [Complete](Complete.lean) | [0](Complete.log) | [0](Complete.replay) |
| [Statements](Statements.lean) | [0](Statements.log) | [0](Statements.replay) |

The seven theorems printed by Statements.lean depend only on propext, Classical.choice and Quot.sound. Every delivered Lean source was compared byte for byte against the corresponding source used for compilation. Replay uses Lean's own kernel relative to imports. It does not independently recheck Mathlib. The source checksums are in SHA256SUMS.
