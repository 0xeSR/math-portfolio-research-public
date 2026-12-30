# Convex peeling constants and the planar 4/3 question

**Research record R195** · Yale research correspondence · Charles Smart

Faculty research matches: Charles Smart

**Research target.** Exact rational-series representation and deterministic enclosures for convex peeling constants

[Read the paper](Manuscript/R195_Deterministic_Enclosures_for_Convex_Peeling_Constants.pdf)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Historical research archive](archived_research/)

**Original-question coverage:** Partial or pending review. Computable enclosures for the constant; the suggested planar value 4/3 remains undecided.

Primary Problem 1.4 asks determine α and notes a numerical suggestion 4/3. Exact finite rational stationary-reward series plus terminating deterministic enclosure algorithm, prior Calder–Smart cell theorem. 8 axiom-free Lean arithmetic declarations. New internally audited stationary-cap identities and integer-only rational integration strengthen the planar bound to 0.694≤1/α₂<0.788623; 3/4 remains inside. Full in exact computable-expression sense, not closed-form equality decision.

[Supporting formal notes](Supporting_Formal_Notes/) · [Additional proof verification](Proof_Updates/)

## Formal verification and reproducibility

**Formal result:** PRINCIPAL SCOPED ALL-D ABSOLUTELY CONVERGENT RATIONAL SERIES

Four root strict+kernel Lean4.33 Std modules: actual finite transition weights, exact row and common-reset decomposition, trivial D kernel/stationary reward, chord surplus and relative quantization/coupling error, exact telescoping and reciprocal bound. Written all-d periodic Poisson and cell approximation audited; finite exact toy checks.

**Assumptions and remaining formalization:** Named real convex hull, Poisson regeneration, finite-dimensional inverse/ergodic law, prior CS Thm2.12 and uniform rate proof written/external. Formula not elementary closed form or effective error constant; deterministic exclusion of alpha_2=4/3 not proved. Historical priority unconfirmed.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Exact finite rational stationary-reward series plus terminating deterministic enclosure algorithm, prior Calder–Smart cell theorem. 8 axiom-free Lean arithmetic declarations. New internally audited stationary-cap identities and integer-only rational integration strengthen the planar bound to 0.694≤1/α₂<0.788623; 3/4 remains inside. Full in exact computable-expression sense, not closed-form equality decision.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.

**December 29 exact new lower certificate:** 347/500≤1/α₂<0.788623, [rational integration, code and Lean arithmetic evidence](Proof_Updates/Exact_694_Bound_Dec29/POINTWISE_CAP_NOTE.md). An exact two-contact Palm and adjacent-corner improvement is [documented here](Proof_Updates/Two_Contact_Palm_Dec29/TWO_CONTACT_PALM.md); it still does not certify comparison to 3/4. Simulation is marked exploratory and excluded as mathematical evidence.
