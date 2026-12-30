# Supplement: the dimer probability map

**Supplementary proof record R118** · [K010](../Question_Editions/kenyon-010/kenyon-010.pdf) · [K011](../Question_Editions/kenyon-011/kenyon-011.pdf)

Faculty research matches: Richard Kenyon

**Published question editions:** [K010 — degree of the dimer probability map](https://doi.org/10.5281/zenodo.25731939) · [K011 — nonreal inverse of positive marginals](https://doi.org/10.5281/zenodo.25733362). R118 is the companion source record for these two papers, not an additional distinct resolution or DOI.

**Research target.** Planar dimer real-probability / non-real weight inverse counterexample

[Read the paper](Manuscript/R118_The_Degree_of_the_Dimer_Marginal_Map_and_Nonreal_Inverses.pdf)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Subsequent proof development](latest_post_master/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Kenyon Problem 2 · Full answer: the generic degree for each connected nondegenerate bipartite graph is the signed Euler characteristic of its nonzero partition torus; positive real marginals can have nonreal inverse gauges.

The general degree formula and exact finite semialgebraic computation follow directly from Huh arXiv:1207.0553 Theorem 1, explicitly credited. Written proof includes multi-affine elimination, nongeneric coefficient example, and unchanged explicit rim–hub counterexample and degree results. The general Euler characteristic deduction is not Lean-verified; no first likelihood-degree theorem or closed graph-theoretic formula claimed.

[Supporting formal notes](Supporting_Formal_Notes/)

## Formal verification and reproducibility

**Formal result:** PRINCIPAL GENERIC CLOSED: FULL GAUGE + POSITIVE UNIQUENESS

Finite complex-pair marginals/gauge obstruction and planar drawing (12-vertex, 10-vertex), exact covariance rank, finite differential and all-order rim-hub normalized symmetric inverse/gauge classification; written gluing/degree/real chamber audits.

**Assumptions and remaining formalization:** Named Mathlib ℝ/ℂ instantiation, actual standard polynomial splitting interface, affine marginal coordinate identification and external priority. Broader arbitrary-graph claims not advanced.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Projective full inverse fiber on explicit pole-safe chart incl. rank-one infinity; generic degree m-1 and local holomorphic sheets through symmetric target, exactly one nearby positive class. Written root audit PASS; no new named complex/IFT Lean.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.
