# GSW002 — Residual variance of the randomized Gram–Schmidt Walk

Primary source: Harshaw, Sävje, Spielman and Zhang, arXiv:1911.03071v7, §7.3, following Theorem 7.6 (https://arxiv.org/html/1911.03071v7#S7.SS3). Under their four explicit finite-population assumptions and slow tuning φ→1, the normalized HT variance differs by o(1) from the mean squared least-squares residual. No residual delocalization or positive limiting variance assumption enters the theorem. This answers the conjecture in a specific mild-regularity regime, not the stronger theorem under the first two assumptions alone. Earlier related exact-variance regimes are credited (Chatterjee–Dey–Goswami, arXiv:2305.12512). Priority is not established.

- Manuscript: `GSW002.pdf` / `GSW002.tex`.
- Formal source and fresh verification: `Lean_Source_and_Verification.zip`.
- Principal endpoint: `SpielmanGSWGeneral.source_variance_equality`.
- 29-module strict source replay; independent kernel check of final dependency closure passed; only standard axioms.

This is the single existing source ID GSW002. Do not classify as a solution to the two-assumption-only stronger conjecture.

**Zenodo preprint:** [10.5281/zenodo.25792873](https://doi.org/10.5281/zenodo.25792873).
