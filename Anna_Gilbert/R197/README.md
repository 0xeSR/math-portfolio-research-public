# Metric repair at treewidth three and pathwidth four

**Research record R197** · Yale research correspondence · Anna C. Gilbert

Faculty research matches: Anna C. Gilbert, Jamie Tucker-Foltz

**Research target.** Exact treewidth and pathwidth tractability thresholds for metric repair

[Read the paper](Manuscript/R197_Exact_Treewidth_and_Pathwidth_Thresholds_for_Metric_Repair.pdf) · **[Published preprint (Zenodo DOI 10.5281/zenodo.25733456)](https://doi.org/10.5281/zenodo.25733456)** · [Published source and verification package](Published_Verification/R197_Lean_Source_and_Verification.zip)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Historical research archive](archived_research/)

**Original-question coverage:** Gilbert Q2 · Full written answer in positive binary integer unit-cost model: under P≠NP, first hard treewidth and pathwidth are 3 and 4, respectively, for both repair modes.

Full written exact width thresholds. 77 source modules independently passed strict Lean 4.33 compilation and kernel checking (372 named reports). Q2SchedulerBlock.graph_scheduler_final verifies actual finite simple graph and supplied width-three path decomposition to labelled elementary scheduler, exact both-mode repair-budget equivalence and uniform polynomial maximal-table bound; actual generated/pruned/memoized program checked. Standard RAM/bit-complexity model, fixed-width decomposition algorithm and Partition hardness are written/external.

[Additional proof verification](Proof_Updates/)

## Formal verification and reproducibility

**Formal result:** EXACT LOWER REDUCTION; RAW GRAPH, SIGNED LOCAL RECURRENCE AND GLOBAL TRACE COMPONENTS

Actual PARTITION rail both modes, width-three tree/width-four path decompositions, injective straight-line embedding and nonintersection. The upper-algorithm Lean modules check raw ordered path decomposition, actual graph assembly, exact local profiles, minimum-expansion priority and recent-origin recurrence, disjoint route switches, phase geometry, joint-extremal threshold and actual suffix replay.

**Assumptions and remaining formalization:** Complete pathwidth-three algorithm and global polynomial trace dictionary are written. Actual global marked-path trace and dictionary bound verified. The labelled elementary scheduler and graph-budget equivalence are verified; standard RAM/bit-complexity accounting and source complexity results remain written/external. Standard source complexity theorem and dense graph assembly not fully Lean.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Full written exact width thresholds. 77 source modules independently passed strict Lean 4.33 compilation and kernel checking (372 named reports). Q2SchedulerBlock.graph_scheduler_final verifies actual finite simple graph and supplied width-three path decomposition to labelled elementary scheduler, exact both-mode repair-budget equivalence and uniform polynomial maximal-table bound; actual generated/pruned/memoized program checked. Standard RAM/bit-complexity model, fixed-width decomposition algorithm and Partition hardness are written/external.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.
