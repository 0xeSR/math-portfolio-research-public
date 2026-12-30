# Metric repair parameterized by solution size

**Research record R199** · Yale research correspondence · Anna C. Gilbert

Faculty research matches: Anna C. Gilbert, Jamie Tucker-Foltz

**Research target.** Solution-size parameterized hardness of graph metric repair, even two input weights

[Read the paper](Manuscript/R199_Two_Weight_Metric_Repair_from_Multicolored_Clique.pdf) · **[Published preprint (Zenodo DOI 10.5281/zenodo.25733473)](https://doi.org/10.5281/zenodo.25733473)** · [Published source and verification package](Published_Verification/R199_Lean_Source_and_Verification.zip)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Gilbert Q4 · Full written answer, prior-dependent: metric repair parameterized by changed edges is W[1]-hard in both modes.

Exact two-weight clique/cut/repair reduction over arbitrary positive ordered field verified, including actual weighted trails. Prior undirected length-bounded-cut W[1]-hardness and Fan et al. transfer also imply hardness; no first hardness claim.

[Supporting formal notes](Supporting_Formal_Notes/)

[Additional proof verification](Proof_Updates/)

## Formal verification and reproducibility

**Formal result:** PRINCIPAL EXACT FINITE CLIQUE-TO-CUT-TO-INTEGER-REPAIR EQUIVALENCE REVIEWED

Lean 4.33, strict compilation and independent kernel replay: actual finite multicolored clique, literal subdivided graph and both-direction walk cut, explicit potential and two-weight integer ordinary/increase-only repair equivalences; exact clique_iff_cut and clique_iff_repairs. Written reverse for arbitrary nonnegative real repaired weights.

**Assumptions and remaining formalization:** Named real-weight graph model and formal complexity theory not replayed. W[1]-hardness consequence uses known Multicolored Clique hardness and written polynomial size; no first hardness, fixed two values universal across inputs, or planar two-weight result. Original pinned owner package separate.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

No subsequent revision cataloged.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.
