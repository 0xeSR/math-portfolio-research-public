# Checks and reports

[Overview](../README.md) · [Lean builds](../lean/README.md) · [Coverage](../VERIFICATION.md)

## What was run on 27 December 2026

| Check | Evidence |
|---|---|
| Source identity | [165 proof modules and both example files compared with the 26 December bundle](origin.txt) |
| Toolchain | [Lean version and nine Git revisions](toolchain.txt) |
| Fresh modular build | [Compiler driver output](lean_modules.txt) · [Source hashes](../lean/logs/sources.sha256) |
| Fresh merged-source build | [Result](lean_combined.txt) · [Full compiler log](../lean/logs/one_pass.txt) |
| Trial extraction | [Lean combined run repeated after extracting the Lean folder](lean_extracted.txt) |
| Agreement | [840 axiom sets and 102 types](../lean/logs/crosscheck.txt) |
| Lean execution | [312 repairs](../lean/examples/repairs.txt) · [Independent check](../lean/examples/results.txt) |
| Python programs | [Commands and results](regressions.txt) · [Driver](regressions.py) |

The stored reports use the same installed Lean and Mathlib in two different build arrangements. Finite tests provide extra checks on definitions, examples and implementations. They cannot establish the asymptotic claims or replace the hand proofs.

## Replay the finite checks

From the bundle root, in a separate Python 3.13 virtual environment with [these packages](../code/requirements.txt) installed, run `python3 -B checks/regressions.py`. Pass one or more question numbers to limit the run, for example `python3 -B checks/regressions.py 2 5`. The program uses fresh processes, leaves assertions enabled and sets a fixed hash seed. By default it prints results and preserves the recorded files. Use `--save` with a new destination for separate reports. The code directory contains older supplementary experiments as described in [the code guide](../code/README.md).

| Topic | Program | Arguments | Fresh output |
|---|---|---|---|
| [Q1](../questions/Q1.md) | [check_six.py](../code/check_six.py) | — | [Output](regressions/Q1_check_six.txt) |
| [Q1](../questions/Q1.md) | [bivalued_v3_check.py](../code/bivalued_v3_check.py) | — | [Output](regressions/Q1_bivalued_v3_check.txt) |
| [Q1](../questions/Q1.md) | [bivalued_L2.py](../code/bivalued_L2.py) | `MR` | [Output](regressions/Q1_bivalued_L2.txt) |
| [Q2](../questions/Q2.md) | [check_rails.py](../code/check_rails.py) | — | [Output](regressions/Q2_check_rails.txt) |
| [Q2](../questions/Q2.md) | [tw3_partition.py](../code/tw3_partition.py) | — | [Output](regressions/Q2_tw3_partition.txt) |
| [Q2](../questions/Q2.md) | [check_disjoint_traces.py](../code/check_disjoint_traces.py) | — | [Output](regressions/Q2_check_disjoint_traces.txt) |
| [Q2](../questions/Q2.md) | [check_path_three.py](../code/check_path_three.py) | — | [Output](regressions/Q2_check_path_three.txt) |
| [Q2](../questions/Q2.md) | [pw3review_review_pw3.py](../code/pw3review_review_pw3.py) | `13 40 80` | [Output](regressions/Q2_pw3review_review_pw3.txt) |
| [Q3](../questions/Q3.md) | [check_interval_tw2.py](../code/check_interval_tw2.py) | — | [Output](regressions/Q3_check_interval_tw2.txt) |
| [Q4](../questions/Q4.md) | [check_clique.py](../code/check_clique.py) | — | [Output](regressions/Q4_check_clique.txt) |
| [Q4](../questions/Q4.md) | [clique_to_cut.py](../code/clique_to_cut.py) | `40` | [Output](regressions/Q4_clique_to_cut.txt) |
| [Q5](../questions/Q5.md) | [check_ranked_dag.py](../code/check_ranked_dag.py) | — | [Output](regressions/Q5_check_ranked_dag.txt) |
| [Q5](../questions/Q5.md) | [dag_reduction_check.py](../code/dag_reduction_check.py) | `2 60` | [Output](regressions/Q5_dag_reduction_check.txt) |
| [Q5](../questions/Q5.md) | [greedy_literal_kappa.py](../code/greedy_literal_kappa.py) | `12 6` | [Output](regressions/Q5_greedy_literal_kappa.txt) |
| [Q5](../questions/Q5.md) | [deficit_dag.py](../code/deficit_dag.py) | — | [Output](regressions/Q5_deficit_dag.txt) |
| [Q6](../questions/Q6.md) | [check_er_exposure.py](../code/check_er_exposure.py) | — | [Output](regressions/Q6_check_er_exposure.txt) |
| [Q7](../questions/Q7.md) | [ladder.py](../code/ladder.py) | — | [Output](regressions/Q7_ladder.txt) |
| [Q8](../questions/Q8.md) | [check_expansion.py](../code/check_expansion.py) | — | [Output](regressions/Q8_check_expansion.txt) |

## Recreate the ZIP

From the bundle root, run `python3 -B checks/repack.py ../repacked` to write a second ZIP and detached SHA-256 in a fresh directory. The [packing tool](repack.py) uses only the files listed in the manifest, fixed timestamps, normalized permissions and sorted names. Exact compressed bytes can depend on the Python and zlib versions.
