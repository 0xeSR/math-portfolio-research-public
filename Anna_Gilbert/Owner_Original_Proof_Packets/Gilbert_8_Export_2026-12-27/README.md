# Eight questions from Anna C. Gilbert and coauthors

**Research export · 27 December 2026**  
Metric repair and average hyperbolicity · Unrefereed · Lean 4.24.0

[Verification report](VERIFICATION.md) · [Lean index](lean/INDEX.md) · [Build instructions](lean/README.md) · [Experiments](checks/README.md) · [Sources](SOURCES.md)

Four principal results have Lean proofs in the scopes below. Four have checked components and further obligations. Each question links to the paper that posed it, a written argument, the exact Lean declarations, test evidence and remaining limitations. The numbering is local to this project.

## Results

| Question | What the work establishes | Formal coverage |
|---|---|---|
| [Q1 · Two weights on planar graphs](questions/Q1.md) | Weights 1 and 6 suffice for the proposed hardness reduction in both modes. | **Partial.** Equivalence and cycle-space certificate. Geometric and complexity steps remain external. |
| [Q2 · Width thresholds](questions/Q2.md) | Treewidth 3 is the proposed threshold under P ≠ NP. Pathwidth lies between 3 and 4. The draft argues for 4. | **Partial.** The rail reduction and revised switch bounds pass. The global pathwidth-three algorithm still needs formal verification. |
| [Q3 · Treewidth two](questions/Q3.md) | Both modes have an executable optimal repair algorithm for positive integer lengths and unit modification costs. | **Verified in scope.** Includes a polynomial bound for the specified operations. |
| [Q4 · FPT by solution size](questions/Q4.md) | A fixed-parameter algorithm would imply FPT = W[1]. | **Partial, conditional.** Checked reduction and query bounds. External complexity results and implementation costs. |
| [Q5 · Approximation](questions/Q5.md) | Even one positive deficit obstructs polylogarithmic approximation unless NP ⊆ ZPP. Counting all signed deficits changes the question. | **Partial, conditional.** Reduction and greedy incidence result. The all-cycle lower bound for arbitrary algorithms remains open here. |
| [Q6 · Sparse random graphs](questions/Q6.md) | Mean slimness is asymptotic to ½ log_λ n on a largest component for fixed λ > 1, with a matching lower bound on mean minsize. | **Verified in scope.** Fixed λ and the stated geodesic sampling. |
| [Q7 · Fitting a tree](questions/Q7.md) | Bounded average slimness can coexist with linear mean additive tree error on marked points. | **Verified in scope.** The separate all-vertices extension is a hand proof. |
| [Q8 · Expanders](questions/Q8.md) | Mean four-point defect is at most 9d/α for maximum degree d and edge expansion at least α > 0. | **Verified in scope.** Other triangle statistics require separate results. |

MR means unrestricted metric repair. IOMR permits only increases. Both minimize the number of edges changed unless a note explicitly studies other costs. For Q6–Q8 the choice of sampling measure and geometric statistic is part of the theorem.

## Verification at a glance

- **165 proof modules, 840 named theorems and lemmas.** The original 156 modules and nine supplementary modules now share one [generated audit](lean/Audit.lean). The counts include intermediate results.
- **Two fresh Lean builds.** The modular and combined-source runs agree on all 840 axiom sets and [102 selected signatures](lean/logs/statements.txt). Both use the same Lean kernel and pinned Mathlib. [Comparison](lean/logs/crosscheck.txt)
- **312 actual Lean solver executions** matched independent exhaustive optima. [Results](lean/examples/results.txt)
- **18 finite check programs** ran across the eight questions. [Commands and outputs](checks/README.md)

## Check a downloaded copy

After extraction, run this command in the folder containing this file. Python 3.10 or newer suffices for the offline check.

```sh
python3 -B checks/verify_export.py --strict
```

This checks the [file manifest](SHA256SUMS.txt), local navigation, recorded proof reports and the 312 saved outputs. For a fresh compilation, follow [the Lean instructions](lean/README.md). For the empirical checks, see [the code guide](code/README.md).

## Bundle map

| Folder | Contents |
|---|---|
| [questions](questions/Q1.md) | Eight individual guides, Q1 through Q8, with links to source lines and printed signatures |
| [notes](notes/README.md) | Seven mathematical manuscripts with corrected scope and cross-references |
| [lean](lean/README.md) | Full portable proof sources, pinned dependency files, build tools, audit logs and executable examples |
| [checks](checks/README.md) | Source comparison, dependency record, release checks and fresh regression outputs |
| [code](code/README.md) | Python implementations, small-instance tests and separately labelled historical experiments |

This archive records project results and their verification status. It makes no claim of publication, independent peer review or priority.
