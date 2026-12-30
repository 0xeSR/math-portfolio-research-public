# Smooth tight maps with interior in every multiplicity stratum

**Research record R182** · Yale research correspondence · Charles Smart

Faculty research matches: Charles Smart

**Research target.** Explicit smooth tight maps in every dimension with all S_k having interior

[Read the consolidated paper](Manuscript/R182_Smooth_Tight_Maps_with_All_Principal_Multiplicities.pdf) · [Consolidated proof materials](Consolidated_Verification/R182_Lean_Source_and_Verification.zip) · [Source-scope audit](SOURCE_SCOPE_AUDIT.md)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Complete written response to the literal open-ended Question 5.5: the smooth nontrivial all-strata examples answer existence; the new exact finite stress criterion and quantitative cap-relative principal-direction alignment answer general behavior for arbitrary differentiable Lipschitz maps. Not a complete pointwise PDE classification.

https://arxiv.org/pdf/1006.1741 Q5.5 has two clauses; the integrated manuscript gives the explicit smooth example and the general finite stress criterion and concentration theorem. Owner 4.37 endpoint reported, fresh generic strict+kernel checked with scalar exp interface; named real instance pending.

## Formal verification and reproducibility

**Formal result:** PRINCIPAL FULL GENERIC SMOOTH TIGHT EXAMPLE UNDER EXPLICIT SCALAR EXP INTERFACE REVIEWED

Fresh strict+kernel 750-line generic complete-order field proof: actual all-order flat derivatives, slope/contractivity, diagonal Frechet derivative and full coefficient jets, saturated-segment tightness, exact Gram largest eigenspace, every multiplicity open ball, non-affine. 11 standard-axiom principal reports. Real exp interface supplied in writing.

**Assumptions and remaining formalization:** Named Mathlib real exp/ContDiff/finrank instantiation and original pinned 4.37 TightMaps.question_5_5 not freshly replayed. Earlier principal check is the open-cube existence example; eight new strict supporting finite algebra declarations cover stress work, cap normalization and alignment. The full continuum proof is written, not machine verified; no local PDE classification or priority claim.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

December 29: [Independent written general-strata proof supplement](Proof_Updates/Finite_Stress_Closure_Dec29/R182_Tight_Stress_Supplement.pdf), [scope and verification](Proof_Updates/Finite_Stress_Closure_Dec29/STATUS.md). Independent Astra audit found no mathematical gap in source interpretation or the cap-relative stress criterion. Strict Zenodo gate remains held.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.

## Consolidated December 30 edition

The primary manuscript now integrates the prior December 29 stress supplement, answering both literal clauses of Q5.5. See SOURCE_SCOPE_AUDIT.md. The complete proof of the stress characterization is written; the Lean proof package contains an archived generic smooth existence theorem and separately scoped finite stress algebra. No end-to-end continuum formalization or classification claim.
