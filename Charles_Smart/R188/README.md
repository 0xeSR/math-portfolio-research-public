# Exact square Abelian sandpile patterns

**Research record R188** · Yale research correspondence · Charles Smart

Faculty research matches: Charles Smart

**Research target.** Exact square Abelian sandpile patterns for every n, one-dimensional defects and power-of-three interior defect-free case

[All-size paper](Manuscript/R188_Square_Sandpile_Proposed_All_Size_Proof.pdf) · [Power-of-three paper](Manuscript/R188_Powers_of_Three_Proposed_Proof.pdf)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Smart Q20–21 · Complete written answer to OP2 exact all-size pattern-convergence rate 1−L^k r/n. Partial answer to OP3 power-of-three defect-free periodic interior with an explicit patch-boundary buffer.

Two independently audited all-order physical proofs: actual contact incidence, periodic odometer gluing, exceptional junction heights, ordered string burning, continuum support/area comparison. For n=3^m refined support-tail bound yields explicit (3/4)√(2c_D) defect-free interior buffer. Two workers produced 22 and 20 new strict/kernel Lean declarations in exact local geometry, burning, contact recurrence, normal cones and tail arithmetic. Named physical all-size placement, real topology/LPS inputs and continuum theory remain written; no full end-to-end Lean or external specialist verdict.

[Supporting formal notes](Supporting_Formal_Notes/)

[Additional proof verification](Proof_Updates/)

## Formal verification and reproducibility

**Formal result:** REVIEWED SCOPED ALL-SIZE ARC COUNTS AND FINITE CERTIFICATE

Five root strict and independent Lean4.33 kernel modules: actual recursive Stern–Brocot primitive vector determinant order, exact all-odd count/error and power-three formula, indexed Descartes n² area identity, literal finite parity-chain tiling, curl gluing and finite ordered-cycle least action.

**Assumptions and remaining formalization:** Named Pick and LPS geometry written/external. Actual Apollonian geometry, continuum topology and source interfaces are not all machine-formalized. OP2 is a complete written answer; OP3 remains partial. Historical priority unconfirmed.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Later written proofs and strict supporting checks are documented below.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.


**[Published preprint v2 (Zenodo DOI 10.5281/zenodo.25743955)](https://doi.org/10.5281/zenodo.25743955)** · [Original v1](https://doi.org/10.5281/zenodo.25733514) · [Concept DOI](https://doi.org/10.5281/zenodo.25733513) · [Published source and verification package](Published_Verification/R188_Lean_Source_and_Verification.zip)

**December 29 supplement:** Q21 remains partial. This supplement establishes the curvature-one strict continuum interior, with the nonunit-curvature problem reduced to six tip caps; level ≥1 exceptional triple junctions are exterior or on the boundary. The ordinary tip cap and parent-inheritance step remains open. Eight supporting Lean endpoints passed; the entire geometric theorem is not formally replayed. [Proof supplement](Proof_Updates/Independent_Scope_Advance_Dec29/manuscript.pdf).

**Additional tip-cap progress:** exceptional terminal junctions excluded at every level; line-parent cases covered at all curvatures, primitive axis legs covered, and arbitrary line-free off-axis remainder reduced to k<c−1. Six fresh strict supporting Lean declarations. No general Q21 closure. [Proof and scope](Proof_Updates/Independent_Scope_Advance_Dec29/TIP_CAP_ADVANCE.md).

[December 29 public verification supplement](Published_Verification/Version_2/README.md): 14 checked supporting declarations; original files retained. Q21 remains partial.

**Further December 29 written advance:** [all-order strict-tip closure with independent scope audit](Proof_Updates/All_Order_Tip_Closure_Dec29/INDEPENDENT_SCOPE_AUDIT.md). The previous buffer is removed for instantiated finite patches (d≤m−1), conditional on the archived written geometric/odometer inputs. Deep limiting patches d≥m under an absolute-diameter interpretation remain open. OP3/Q21 remains partial; no full Lean claim or new public version.

**Unbounded deeper common-phase obstruction:** [parametric exact proof](Proof_Updates/All_Order_Tip_Closure_Dec29/UNBOUNDED_COMMON_PHASE_PROOF.md) and independently reviewed symbolic/integer certificate; rules out one common translation for arbitrarily large absolute-size missing continuum patches. The per-point local r-match reading of the original wording remains distinct and unresolved. Full Lean for the unbounded theorem is not claimed.
