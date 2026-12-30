# Programs and finite checks

[Overview](../README.md) · [Exact commands and fresh results](../checks/README.md) · [Formal proof sources](../lean/INDEX.md)

The recorded regression environment used Python 3.13.5, NetworkX 3.7, NumPy 2.5.5 and OR-Tools 9.15.6755. [requirements.txt](requirements.txt) pins the full tested set. The following commands use a separate virtual environment. The package installation may require network access. Run them from the bundle root.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r code/requirements.txt
.venv/bin/python -B checks/regressions.py
```

On Windows the virtual environment’s executable is `.venv\Scripts\python.exe`. To run only the pathwidth and approximation suites, pass `2 5` after the regression script name. Preserve assertions when running individual scripts.

## What to inspect

| Question | Main programs |
|---|---|
| [Q1](../questions/Q1.md) | [The direct weight-1/6 construction](check_six.py), [ratio up to 3 for MR](bivalued_L2.py) and [the two L = 3 gadgets](bivalued_v3_check.py) |
| [Q2](../questions/Q2.md) | [Direct rail construction](check_rails.py), [normalized solver](path_three.py), [transition test](check_path_three.py) and [simultaneous swaps](check_disjoint_traces.py) |
| [Q3](../questions/Q3.md) | [Interval solver](interval_tw2.py) and [independent checks](check_interval_tw2.py) |
| [Q4](../questions/Q4.md) | [Replicated cut gadget](check_clique.py) and [an earlier variant](clique_to_cut.py) |
| [Q5](../questions/Q5.md) | [Ranked private weights](check_ranked_dag.py), [constant private weights](deficit_dag.py), [subdivision variant](dag_reduction_check.py) and [signed deficit count](greedy_literal_kappa.py) |
| [Q6](../questions/Q6.md) | [Five-vertex exposure and thinning checks](check_er_exposure.py) |
| [Q7](../questions/Q7.md) | [Small marked ladders](ladder.py) |
| [Q8](../questions/Q8.md) | [All connected atlas graphs on two to seven vertices](check_expansion.py) |

The direct Q1, Q2, Q4, ranked Q5 and Q8 checks were added for this export. The Q4 check compresses each replicated hard path to its length and tests the cut step. It uses 32 small instances with two or three colors. A larger exploratory run was stopped because of runtime. The ranked Q5 check reuses the cycle enumeration in `deficit_dag.py` with a new flag. The default constant-weight check is unchanged.

## Historical material

The 31 files under `history/` are earlier experiment outputs cited in the notes. Fresh runs and historical logs are separated. The [fresh reports](../checks/README.md) are the authoritative list of programs rerun for this export. Additional scripts support the earlier profile, gadget and stress-test discussions. Some are exploratory and may run for a long time or write candidate files when invoked separately. The regression driver runs only the listed programs, in isolated processes.
