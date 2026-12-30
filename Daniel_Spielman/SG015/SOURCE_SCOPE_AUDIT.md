# SG015 — weighted low-stretch spanning-tree running time

Status: complete written source-level solution, independently reviewed; supporting Lean verification, not fully formalized. Not published. Do not conflate with SP:SG018 (method-specific approximation-ratio lower bound) or SP:SG009 (leverage-proportional sparsifier multipliers).

## Source and claim
Elkin–Emek–Spielman–Teng, Lower-stretch spanning trees, SIAM J. Comput. 38 (2008), §6, p. 628 / arXiv:cs/0411064v5 PDF p. 22. Their running-time question is distinct from their O(log n) stretch question. The manuscript proves a deterministic weighted construction in O(m log n) unit-cost comparison/arithmetic time, for arbitrary positive physical edge lengths, with average stretch O(log n (log log n)^4), which is asymptotically within the original O(log² n loglog n) stretch bound. It does not claim improved runtime of unchanged original code, O(log n) stretch, metric shortest-distance denominator, or finite-bit arithmetic complexity.

The novel reduction is a size-gated Kruskal partition, rooted chunk/residual construction and lifting lemma, used with the published KMP Theorem 5.1 / 5.10. The independent reviewer checked the unique big cores, connected skeleton/residual partition, all boundary bottleneck cases, MST cycle exchange, root detour 7k, total stretch lift, multiplicity compression and the time bound. No fatal mathematical gap was found. The original EEST decomposition and KMP low-stretch solver are cited rather than claimed as new.

Primary-source comparison includes EEST cs/0411064v5, KMP 1102.4842v4, ABN 0808.2017, Abraham–Neiman DOI 10.1137/17M1115575, Stretching Stretch 1401.2454, Hajiaghayi 2611.05189 (polynomial time, expressly not near-linear), and Dorkofikis et al. 2609.35136 (soft-O(m), expected O(log^5 n), polynomially bounded integer lengths). Targeted searches found no exact prior matching this reduction or combination of exact time and original stretch, but historical priority is not certified.

## Reproduction
The canonical manuscript is SG015.tex/SG015.pdf (A4, 5 pages). It has a generic AI disclosure at the end.

The two Lean files prove:
- Coarsening.lean: recursive weighted-rose-tree skeleton cutting, residual mass conservation, sealed cluster size/height, cluster count.
- WeightedLift.lean: bounded hop-path inequality, lifted crossing stretch and sum arithmetic, parallel multiplicity demand domination.

The graph realization, exact MST cycle-exchange and boundary property, quotient tree construction, KMP published oracle, and asymptotic running-time proof remain written/cited, not machine-formalized. Both Lean files independently replayed using pinned Lean 4.29.0-rc4 + Mathlib, trust=0, warnings as errors. All printed theorem axiom dependencies are only propext, Classical.choice, Quot.sound.

Original check.py: 6,480 exact weighted multigraph/k checks on 800 multigraphs. Independent audit independent_audit.py: 14,010 exact cluster-bound checks across 3,342 labeled weighted tree instances, including all labeled trees through order 5 and two weight classes, plus randomly tied/extreme weighted trees. Exact rational parallel-demand rounding also passed. Neither script executes the KMP oracle; these tests are evidence rather than the proof.

Replay from the pinned Mathlib root:
PATH=/tmp/spielman_toolchain/lean-4.29.0-rc4-linux/bin:$PATH lake env lean --trust=0 -DwarningAsError=true /absolute/path/Coarsening.lean
PATH=/tmp/spielman_toolchain/lean-4.29.0-rc4-linux/bin:$PATH lake env lean --trust=0 -DwarningAsError=true /absolute/path/WeightedLift.lean
python3 check.py
python3 independent_audit.py

The corresponding receipts are Coarsening.strict.log, WeightedLift.strict.log, check.log and independent_audit.log. typeset.log records compilation. SHA256SUMS covers all included source, PDF and replay receipts.
