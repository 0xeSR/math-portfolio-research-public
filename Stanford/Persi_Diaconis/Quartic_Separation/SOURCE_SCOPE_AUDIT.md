# Canonical intake audit: Stanford / Persi Diaconis

**Source ID:** Pak, thesis, Conjecture 2.7.8 (Diaconis), 1997, PDF p.34. Stanford Math235 Spring2026 notes, Remark67 p.41 and Problem75 p.45, are the related present formulation. The exact original total-separation conjecture is fully refuted by the explicit finite partial-sum bound. The separate cutoff assertion and complete rate for arbitrary transposition position are not answered.

## Independent source and proof review
- Harvard mathematics dissertation archival listing confirms Igor Pak, 1997, advisor Persi Diaconis, exact thesis title: https://people.math.harvard.edu/dissertations/index.html .
- Pak's PDF p.34 explicitly fixes k>1, equally weighted k generators of S_n and asserts a universal cubic-log total-separation bound; bibliography [DP] is Diaconis personal communication. Definitions 2.2.1 and 2.2.7 give separation max deficit and total 1 plus positive-time terms: https://www.math.ucla.edu/~pak/papers/time57.pdf .
- Stanford notes explicitly give arbitrary transposition and cycle Problem75, and report worst-case cubic-log and cutoff as distinct conjectural statements: https://web.stanford.edu/~lindrew/math235-2.pdf .
- Independently checked phase cancellation at the transposition, wraparound and rotations, connected step-d cycle, four distinct generators, uniform ordered-pair law, variance limit and finite lower bound, Dirichlet/Rayleigh lower bound, exact TV-to-separation relation and quantifier extension to even n.
- Bounded current search: Diaconis–Saloff-Coste (1993) equation (1.1) is explicitly adjacent swap (1,2), not this distant transposition. Wilson 2003 (arXiv:math/0210469) analyzes Rudvalis and adjacent-swap variants. No matching quartic counterexample found in targeted searches on Pak's exact conjecture, distant transpositions, generalized Rudvalis and quartic worst-case mixing. Not a guarantee of novelty.

## Verification
Original source package retained byte-for-byte. Every entry of its SHA256SUMS checked. Both supplied logs contain exactly twelve source hashes matching the preserved byte contents, twelve module_exit=0 and one build_exit=0. Both reports identify Lean 4.19.0; root report identifies Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Original replay.sh pins both and uses --trust=0, and independent audit describes isolated trust-zero replay. All printed axiom sets contain only standard Lean axioms (propext, Classical.choice, Quot.sound); no source admission/custom axiom/native_decide matches. No fresh actual pinned Lean 4.19 replay was possible in the current environment; the receipts are supplied historical evidence, not a newly performed independent kernel replay.

Principal endpoint: SlowCycle.diaconis_1997_false in Original_Proof_Packet/Lean/Diaconis/SlowCycle/Asymptotic.lean.
Canonical principal proof SHA256: 170369dd6f1af26cceccbf87ea716d00a775c963f3ac94c11e4de52e08de5205.

This formal endpoint rules out a positive universal cubic-log upper bound on quartic partial sums for every l, for any nonnegative upper-envelope of the actual law's pointwise separation deficits. Actual standard separation satisfies those hypotheses. Independent formal generation and four-distinct-moves endpoints pass in supplied receipts. Lean also proves TV >1/144 at quartic times, not the additional written quarter-TV lower bound. The latter follows from the independently checked elementary phase/Rayleigh proof.

Canonical PDF and TeX in Manuscript/. Required author and exact standard AI disclosure included. No publication edits undertaken.
