# Verification report · 27 December 2026

[Overview](README.md) · [All proofs by module](lean/INDEX.md) · [Scope by question](SOURCES.md) · [Rebuild](lean/README.md)

## How to read this report

A verified result here means that Lean checked the indicated principal theorem with its formal definitions and assumptions. A partial result has checked components with a remaining mathematical, modeling or complexity step. Conditional describes dependence on a stated complexity hypothesis and can coexist with partial formal coverage. All research claims remain unrefereed.

| Question | Lean evidence | Boundary of the result |
|---|---|---|
| [Q1](questions/Q1.md) | [SixLayout](lean/SixLayout.lean), [SixReduction](lean/SixReduction.lean), [PlaneEuler](lean/PlaneEuler.lean) and [PlaneMatrix](lean/PlaneMatrix.lean) | Geometric embedding data, Mac Lane’s criterion, source hardness and machine-level construction cost. Wider ratio claims use hand proofs. |
| [Q2](questions/Q2.md) | [RailReduction](lean/RailReduction.lean), [DisjointTraces](lean/DisjointTraces.lean), [TraceGap](lean/TraceGap.lean), [JointLemma](lean/JointLemma.lean) and [OffsetCount](lean/OffsetCount.lean) | Source complexity, encoding and drawing. The pathwidth-three history construction, globally compatible labels, finite descriptions and full work bound remain outside the formal chain. |
| [Q3](questions/Q3.md) | [RepairOutput](lean/RepairOutput.lean) and [Metered](lean/Metered.lean) | Verified for unit modification costs and positive integer input lengths. The specified operation model does not count machine instructions. |
| [Q4](questions/Q4.md) | [CliqueDriver](lean/CliqueDriver.lean), [CliqueBits](lean/CliqueBits.lean) and [BitResults](lean/BitResults.lean) | Solver contract, effective machine implementation and W[1]-completeness. Negative answer conditional on FPT ≠ W[1]. |
| [Q5](questions/Q5.md) | [DemandProjection](lean/DemandProjection.lean), [DemandBits](lean/DemandBits.lean), [BitResults](lean/BitResults.lean) and [GreedyFamily](lean/GreedyFamily.lean) | External DAG hardness and machine costs. NP ⊄ ZPP for the positive-deficit claim. An all-cycle greedy example uses a hand proof of graph realization. |
| [Q6](questions/Q6.md) | [ERComplete](lean/ERComplete.lean) and [ERPaths](lean/ERPaths.lean) | Verified for fixed λ > 1, a largest component and the stated distributions. Varying λ is outside the result. |
| [Q7](questions/Q7.md) | [FiniteLadder](lean/FiniteLadder.lean) and [ScaledLadder](lean/ScaledLadder.lean) | Verified for marked points and average additive error. The all-vertex extension is a hand result. |
| [Q8](questions/Q8.md) | [Expander](lean/Expander.lean) and [FiniteLadder](lean/FiniteLadder.lean) | Verified for the mean four-point defect. Slimness, minsize and the extra family-specific extensions are separate. |

## Audit trail

1. **Source identity.** All 165 proof modules match both the working sources and the previous 840-declaration archive byte for byte. The [origin comparison](checks/origin.txt) records the prior checksum and maps the nine formerly separate modules to their current names. The example driver and exhaustive checker also match.
2. **Fresh modular run.** [verify.py](lean/verify.py) used an initially empty project build directory. All 165 modules and the generated [Audit](lean/Audit.lean) compiled with [Lean 4.24.0](lean/logs/version.txt). The [toolchain report](checks/toolchain.txt) compares all nine local dependency revisions with the lockfile. The run used installed third-party build artifacts. It did not reinstall or recompile Mathlib.
3. **Coverage.** The audit lists all 840 explicit named theorem and lemma declarations from those modules. Their [transitive axiom reports](lean/logs/Audit.txt) use only `propext`, `Classical.choice` and `Quot.sound`. The checker rejects placeholders and scans the specified source form. This is a statement about the declarations, including their hypotheses. It does not measure the fraction of the research questions solved.
4. **Second run.** [one_pass.py](lean/one_pass.py) orders dependencies, removes project imports and elaborates a single temporary source file importing only Mathlib. The [combined output](lean/logs/one_pass.txt) and the modular audit agree on [all 840 axiom sets and the 102 selected types](lean/logs/crosscheck.txt). The second run uses the same Lean kernel as the first.
5. **Diagnostics.** The modular build emitted 23 nonfatal linter warnings in [Glue](lean/logs/Glue.txt), [MRPseudo](lean/logs/MRPseudo.txt) and [SPExact](lean/logs/SPExact.txt). They concern unused hypotheses, variables, tactics or simplifier arguments. The combined log also contains 23 warnings. They are preserved in full.
6. **Execution and finite tests.** [312 executions](lean/examples/repairs.txt) of the Lean solver were checked for positivity, consistency, mode and optimal change count against [exhaustive enumeration](lean/examples/check.py). A [separate set of 18 Python programs](checks/README.md) ran successfully. These tests do not prove equivalence between the Python and Lean implementations.

## Corrections and open scope

- **Q1.** The Euler proof derives facial parity under the rotation and connectivity hypotheses. The note distinguishes constructing those data from using them.
- **Q2.** One switching time may contain two individual switches. The corrected proof and tests retain this case. The implication from a long trace to a short remaining tail has a formal proof under explicit history assumptions.
- **Q4 and Q5.** The bit-tape result is stronger than a pure oracle charge. It still counts the query length and solver steps, leaving list preparation, stack reversal and decoding or projection work outside the machine proof. A larger exploratory Q4 test was stopped because of runtime. The archived regression suite uses 32 bounded replicated-gadget cases for Q4.
- **Q5.** The revised note distinguishes κ₊ from the signed all-cycle count, and explains why the Lean construction with varying heavy weights preserves the deficit argument. The graph-to-incidence step in the second greedy example is a hand proof.
- **Q6.** The direct probability proof uses reachable spheres. An earlier conditional route could count unreachable vertices at natural distance zero. [The corrected conditional theorem](lean/ERFinal.lean) now includes reachability and is distinct from the direct result.
- **Q7.** The tree-comparison citation is corrected to [Theorem 3.5](https://arxiv.org/pdf/2409.01010#page=6), and the note distinguishes sample conventions.

The export omits platform-specific compiled objects, environment files, local installation paths, unrelated work and earlier archives. Use [the build guide](lean/README.md) to regenerate local objects without modifying this record.
