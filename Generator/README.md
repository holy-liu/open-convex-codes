# From safety automata and finite observations to open convex neural codes

Local research distribution · 29 December 2026 · Prepared for Zhipeng Liu with OpenAI Codex

[Mathematical note](Extraction.md) · [Standalone Lean source](Neural.lean) · [Checked runtime identities](RuntimeProof.lean) · [Examples](examples.json)

## Running the generator

The following examples work in PowerShell in this folder on the original machine. The script launches Lean 4.33.1 with the local Mathlib installation. It passes arguments directly to the executable definitions. The first start can take some time.

```powershell
.\Run.ps1 graph 0 '1,3' '3,1'
.\Run.ps1 graph 0 '1,1' '2,2'
.\Run.ps1 stage 10 8
.\Run.ps1 pad 2 4 3
.\Run.ps1 assemble 2 2 2 '_/1,5' '0,2/3'
```

On another machine, install Lean with Lake and use the included toolchain and Mathlib pin. From this folder run the following commands.

```sh
lake update
lake exe cache get
lake env lean --run Neural.lean graph 0 1,3 3,1
lake env lean --run Neural.lean stage 10 8
```

| Mode | Arguments and interpretation | Guarantee |
| --- | --- | --- |
| `graph` | Start state followed by one successor pair per state, in order from state 0. The pair gives the next state on bits 0 and 1. Leaving the list is permanent rejection. | Exact for binary safety automata. Returns viable states, a prefix of a computable path when one exists, and a finite code. |
| `stage` | A Mathlib program number and a nonnegative step and depth bound. The forbidden set is its halting domain on encoded lists of bits. | `empty` is conclusive. `undetermined` is provisional. The code converges in ordinary realization status for all dimensions. Full oracle correctness can fail even in the limit. |
| `pad` | Number of base labels, number of possible compressed exterior words, program index. | Returns the formula's padding and paired layer. Parameters are supplied by the caller. |
| `assemble` | Base width, slot width, layer, interior list and compressed exterior list. Use commas between labels, slash between words, `_` for the empty word and `-` for no words. | Repeats the slot of each exterior word and appends the resulting words to the interior. Out-of-range labels are rejected by the CLI. This operation does not test geometric validity. |

The codes use zero-based labels. The empty word is implicit even when omitted. Occurrences, order and repeated indices do not affect semantics. Each listed pattern must occur, and no other pattern may occur. All four modes output JSON. Avoid unreasonably large sizes when materializing a table. In particular, the padding example uses illustrative small parameters only.

In the first example state 0 must take bit 0 to state 1, which can then take bit 1 forever. The output has four labels and all 15 proper subsets. In the second example the second step always leaves the array. The result has three labels with nonempty words consisting of the pairs 0,1 and 0,2. It has no open convex realization in any dimension. The two-code choice is sufficient because every nonempty class in this finite-state model contains a computable path. It does not encode the individual paths of the automaton.

## Scope

The earlier [uniform theorem](https://github.com/holy-liu/open-convex-codes/blob/5b90ad742dc4c87d3f41bd1b5692d066afe6d804/UniformSpectrum/Uniformity.md) proves that a total computable selector exists. This package gives a different, zero-background analysis. It proves that increasing exterior tables suffice and bounds their number of changes. The framework still needs a way to select a final table for arbitrary programs. It also needs explicit board and chart data and a running implementation of the interior real-arithmetic tests. No command here is a complete one-shot compiler for unrestricted closed classes.

## Verification

The 12 modules in [verify.py](verify.py) were compiled with warnings as errors and replayed with leanchecker against prebuilt imports. The distribution contains their source, logs and 41 selected axiom reports. The older 174 modules are included, with their original audit, in the unchanged [base archive](UniformSpectrum.zip). A fresh rebuild of that entire base was not part of this run.

```sh
python verify.py --hashes-only
lake env python verify.py
```

The first command checks the local manifest, prior archive digest, replay and axiom reports, the standalone Lean source and the independent examples. The second also rebuilds the earlier modules, compiles and replays the new ones, and runs [Smoke.lean](Smoke.lean). Add `--replay-base` to replay every older module as well. This can take hours. Use Python 3.10 or newer. A complete rebuild requires the Lake setup above.

[RunCore](RunCore.lean) has only two Mathlib imports. [Run](Run.lean) provides argument parsing and JSON output. [Neural](Neural.lean) joins these sources into one file, checked byte-for-byte up to outer whitespace and line endings by the verifier. The geometric theorems apply to the functions in RunCore. The parser, JSON format, launcher and test scripts have been exercised separately. The independent [test program](verify_examples.py) compares 504 short computations with an unpruned interpreter. Neither empirical tests nor kernel replay establish priority or publication quality.

