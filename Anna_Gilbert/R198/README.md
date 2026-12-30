# Optimal metric repair on treewidth-two graphs

**Research record R198** · Yale research correspondence · Anna C. Gilbert

Faculty research matches: Anna C. Gilbert, Jamie Tucker-Foltz

**Research target.** Executable optimal metric repair on treewidth-two graphs, both modes, unit change costs

[Read the paper](Manuscript/R198_A_polynomial_interval_bound_for_the_two_terminal_metric_repair_dynamic_program.pdf) · **[Published preprint (Zenodo DOI 10.5281/zenodo.25733465)](https://doi.org/10.5281/zenodo.25733465)** · [Published source and verification package](Published_Verification/R198_Lean_Source_and_Verification.zip)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Subsequent proof development](latest_post_master/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Gilbert Q3 · Principal answer in stated scope.

Owner export reports complete executable unit-cost positive integer length treewidth-two algorithm in both modes; latest actual DP and graph repair replay has explicit structural graph compilation/encoding interfaces; original pinned replay not independently rerun.

## Formal verification and reproducibility

**Formal result:** PRINCIPAL EXACT LITERAL DP AND POLYNOMIAL TABLE COUNT REVIEWED

Lean 4.33, strict compilation and independent kernel replay:: exact evaluator membership, integral recovery, actual canonical table and least cost rules, injection interval charge, literal total row count ≤s(C+1) for every binary plan, mode and budget, all generic ordered fields. Five-module reproducible source closure.

**Assumptions and remaining formalization:** Global graph-to-plan, pseudometric gluing, graph-level repair and executable sharing/runtime are written complete arguments, not named fresh machine/graph theorems; original pinned 4.24 RepairOutput.correct/Metered.complete owner-only. No arbitrary modification-cost claim.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Actual generated arithmetic execution and optimal graph repair; 12 modules 174 declarations strict Lean compilation and independent kernel replay passed. Structural graph compilation and graph-label encoding unit model remain explicit.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.
