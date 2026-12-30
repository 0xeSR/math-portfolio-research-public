# GSW001 — True covariance is not a subgaussian proxy

One original source-question family: Harshaw–Sävje–Spielman–Zhang, arXiv:1911.03071v5, §8, and Harshaw's 2021 dissertation §2.8 (the corresponding Horvitz–Thompson true-variance tail).

The actual two-unit Gram–Schmidt Walk, with design parameter `0 < φ < 1`, yields imbalance probabilities `φ/4, 1−φ/2, φ/4` at `−2,0,2`. No positive universal covariance multiplier makes the proposed moment generating function inequality true; no positive universal true-variance multiplier gives the corresponding two-sided Horvitz–Thompson tail. This refutes the historical uniform formulations, not the known deterministic proxy bound or parameter-dependent estimates.

- Manuscript: `GSW001.pdf` / `GSW001.tex`.
- Formal source and verification: `Lean_Source_and_Verification.zip`.
- Strict principal endpoints: `SpielmanGSW.literal_covariance_matrix_counterexample`, `SpielmanGSW.ht_true_variance_tail_counterexample`.
- Primary source: https://arxiv.org/pdf/1911.03071v5#page=36

The original question is answered negatively in full, with fresh strict Lean source replay and independent kernel acceptance. The literature review did not locate prior exact counterexamples, but priority remains unconfirmed. This is one result ID, not two.

**Zenodo preprint:** [10.5281/zenodo.25792788](https://doi.org/10.5281/zenodo.25792788).
