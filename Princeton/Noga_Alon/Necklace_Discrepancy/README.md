# Exact-color necklace splitting with bounded value discrepancy

**PR-ALON-03 · Complete resolution · Noga Alon, Princeton University**

[Manuscript (PDF)](necklace-discrepancy.pdf) · [Lean source and verification](Alon_Q6_1ii_Lean_and_Source.zip) · [Source question, §6.2, Question 6.1(ii)](https://arxiv.org/abs/2612.09956v1) · [Verification audit](Verification_Audit.md)

For arbitrary numbers of colors and thieves and nonnegative common bead values, the paper establishes a fair allocation using at most (t−1)(k+1) cuts, with pairwise value discrepancy at most 2(t−1)M, where M is the maximum bead value. The full affirmative answer is also established by the supplied unconditional Lean theorem with discrepancy bound 2tM.

**Lean verification: Yes.** The supplied 21-module Lean 4.33 / pinned Mathlib archive reports a successful trust-zero replay and independent endpoint replay for `AlonNecklace.alon_question_6_1_second`, depending on the three standard axioms. Intake verified all source hashes, receipts and the actual statement. The pinned Mathlib build was not rerun on this computer. The credited prior discrete necklace theorem is composed with its actual proof, not a conjecture axiom.

This answers the second part only, not EF1, the first part of Question 6.1, or Conjecture 1.2. The latter is separately indexed as PR-ALON-01.

**Zenodo:** Zenodo: [10.5281/zenodo.25793178](https://doi.org/10.5281/zenodo.25793178). [Exact fully formalized publication edition (2tM)](Formal_Edition/README.md) available; the sharper written proof remains in the original manuscript above.
