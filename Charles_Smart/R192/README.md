# Weak Bernoulli disorder: absolute continuity in dimension ≥3

**Research record R192** · Yale research correspondence · Charles Smart

Faculty research matches: Charles Smart

**Research target.** Proposed extension of weak Bernoulli absolute continuity/no eigenvalues to every fixed d≥3

**Research status:** Finite supporting Lean checks; upstream stochastic theorem and all-dimensional extension not certified.

[Read the conditional manuscript](Manuscript/R192_Dimension_Transfer_for_Weak_Bernoulli_Disorder.pdf) · [Historical research archive](archived_research/)

**Original-question coverage:** Smart Q25 — 1809.09041 Problem 1.3 weak disorder no eigenvalues d≥3 · Complete written dimension-transfer candidate conditional on Hokanson 2612.05938v1; fixed D≥3, sufficiently weak fixed disorder, almost-sure absolutely continuous spectrum on compact interior neighborhoods. Not an unconditional independently established resolution.

Two independent internal mathematical audits of principal inherited stochastic estimates and dimension transfer found no fatal gap. Common-energy finite-history checks independently strict/kernel replayed. Upstream preprint and reported 558-module formal proof not fully replayed; entire all-D theorem not end-to-end Lean.

[Source and proof audit](Proof_Updates/)

## Formal verification and reproducibility

**Formal result:** FINITE COMMON-ENERGY HISTORY CHECKS

Conditional on unrefereed Hokanson Hexagon 2612.05938; finite common-energy history checks replayed. Two written component audits verify several dimension-dependent transfers, but not the complete stochastic theorem.

**Assumptions and remaining formalization:** The underlying complex analytic, probabilistic and stochastic induction source is a recent unrefereed preprint; the transfer is conditional on its correctness. The entire all-dimensional theorem is not end-to-end verified, not full-spectrum, and should not be represented as an established resolution.

**Archive classification:** CONDITIONAL WRITTEN CANDIDATE

## Subsequent research and verification

Two independent internal mathematical audits of principal inherited stochastic estimates and dimension transfer found no fatal gap. Common-energy finite-history checks independently strict/kernel replayed. Upstream preprint and reported 558-module formal proof not fully replayed; entire all-D theorem not end-to-end Lean. [Inherited stochastic audit](Proof_Updates/INHERITED_STOCHASTIC_PROOF_AUDIT.md) · [Independent second audit](Proof_Updates/SECOND_PRINCIPAL_AUDIT.md)

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.

**December 29 supplement:** Q25 remains partial. The supplement gives a deterministic uniform atom-mass O(σ) bound, arbitrarily weak diagonal bulk eigenvectors in every dimension, absence of atoms at a prescribed deterministic energy and conditional compressed-resolvent readout. Three supporting Lean endpoints passed. The IID Bernoulli all-dimensional legal-state induction remains open; the upstream 3D statement was source-audited but not fully replayed. [Proof supplement](Proof_Updates/Independent_Scope_Advance_Dec29/R192_Spectral_Readout_and_Diagonal_Obstruction.pdf).

**Further December 29 partial supplement:** conditional sufficient exponential-tail criterion for energy-wise spectral readout (rate above log K), sharp abstract random spectral-atom obstruction at equality, and an exact evanescent free-lattice propagation obstruction. Three strict supporting Lean algebra checks. This does not establish the missing IID all-dimensional induction. [Written proof](Proof_Updates/Exponential_Readout_Threshold_Dec29/manuscript.pdf).
