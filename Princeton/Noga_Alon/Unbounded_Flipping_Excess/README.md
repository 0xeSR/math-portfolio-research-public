# No constant additive cut bound for exactly-once fair necklace flips

**PR-ALON-04 · Complete resolution · Noga Alon, Princeton University**

[Manuscript (PDF)](unbounded-flipping-excess.pdf) · [Lean source and verification](Alon_Q4_11ii_Lean_and_Source.zip) · [Source question, §4.6, Question 4.11(ii)](https://arxiv.org/abs/2612.09956v1) · [Verification audit](Verification_Audit.md)

For every proposed constant C, a finite open necklace with k colours (each multiplicity 2 or 8) exists such that every fair exactly-once flipping sequence has a row requiring more than k+C cuts. This is an unbounded additive excess, rather than merely a single finite counterexample. The prior first-part result is credited.

**Lean verification: Yes.** The supplied ten-module Lean 4.19 and pinned Mathlib archive reports full trust-zero source replay and independent endpoint replay of `Alon411.alon_question_4_11_second`, with only standard axioms. The exact endpoint and source hashes were checked, and the separate finite diagnostic was replayed during intake; the original Lean toolchain was not rerun. No claim about general EF1 or repeated-flip walks.

**Zenodo:** Zenodo: [10.5281/zenodo.25793099](https://doi.org/10.5281/zenodo.25793099).
