# R04 revised manuscript verification and exact next Lean target

Raw source /agent_notes/R04_Operational_Manuscript_v2_raw_tex.md, 162 lines, 23,990 bytes at save. This is a separate post-master v2 retaining verbatim original finite inequality, affine obstruction, CSS reduction, conditioned-rank and two-telescope proof body; title/abstract, operational sections, proper citations and verification are revised. Prior scoped paper and old broader original remain preserved in immutable master. Generic AI disclosure at end uses no model names. Source has not been compiled/rendered in this read-only lane, and is not represented as PDF. Root can materialize/review/compile without altering old archive.

## Scope gate

* Written-audited operational converse, ordinary witness via classical binary test, adaptive pure-stabilizer transcript refinement, tag simulator; NOT newly Lean compiled. Explicit previous broad robustness/magic/helper/majority extensions remain outside v2, preserved only in original history. Positive ordinary rate relies on Devetak coding theorem and standard mutual-information DPI, not re-proved.
* New exact finite-block uniform gap F_e ≤ (1+4^{-r})/2 for every number of uses and r≥1 under precise resource restrictions, including arbitrary decoder. This avoids proving continuity to show zero operational stabilizer capacity. No external expert/priority certification. Optional exponential bound uses McDiarmid.
* Exact proofs and independent audit in /agent_notes/R04_PostMaster_Operational_Bridge_Audit.md.

## Most economical finite Lean closure (not yet implemented)


B. Exact finite chord arithmetic can be entirely Nat/Int, no Real exp/convexity. For M=2r and k∈[0,M], prove
 M * 2^(M−k) + (2^M−1)*k ≤ M*2^M.
This follows because the descending list [2^(M−1), …, 1] has prefix average ≥ whole average, and prefix and total sums equal 2^M−2^(M−k) and 2^M−1. Prove prefix inequality by double sum over prefix/tail values. Then sum over actual choices with k=ℓ. With Eℓ≥r obtain
 2 * (Σ_{choices} 2^(2r−ℓ)) ≤ (#choices)*(2^(2r)+1)
for r≥1. This is precisely rational fidelity chord after division; no probabilistic limit or entropy external. Also exact adaptive scaling from integer factorization (d−d_t)*(d*d_t−1)≥0, equivalent to d_t+1/d_t≤d+1/d for integer d≥d_t≥1. Formalize positive denominator handling in ordered field or cross-multiplied Nat.

C. Actual uniform logical fibers: define syndrome-equivalence of two supported labels e,e' by ∀g,G g→symplecticPair e g = symplecticPair e' g. Under XOR, Δ=e+e' lies in On G^⊥ E. Choose representative when nonempty; map XOR representative is involutive bijection between syndrome fiber and supported normalizer. Define logical equivalence after correction by Δ∈On G E. Each fiber of this quotient relation is translation of On G E, same count; use existing finite exhaustive labels, cardinality/rank powers and translation permutation from R04Finite, R04Rank. Conclude exact count of logical classes 2^ℓ and uniform weights. No quotient type machinery necessary: choose representatives by finite canonical minimal index, prove fibers partition and all cardinal equal; use list filter, dedup/fiber sum. This directly models erased errors (not an arbitrary distribution).


E. Adaptive branch proof still requires actual Clifford conjugation and signed Pauli projection closure on pure stabilizer vectors, computational discard refinement and normalized projector flat Schmidt support. Target minimal generic matrix identities: measurement projectors (I±P)/2, nonzero branch transforms old maximal stabilizer kernel by adjoining outcome; trace-out equals sum over computational projections; full target projector support compression and fidelity scaling. Avoid categorical CPTP axiomatization claiming full end-to-end proof. Prove separately, then compose with tagged original simulator (R04TagRouter.lean actual matrix blocks). Ordinary lower still external coding + DPI, even if finite witness and classical penalty formalized.

Recommended immediate dedicated-lane priority A+B+C, substantial literal finite operational ingredients and no new Mathlib dependency. Then D actual matrix Bessel/Parseval, E branch refinement; report individual exact endpoints and logs. Do not mark v2 fully formalized before real/complex entropy, coding and operational realization interfaces are explicitly discharged.

Root two-pass strict TeX compile PASS; all eight final pages visual inspection PASS, no clipping/overlap. Only harmless underfull paragraph around bibliography. Final exact hashes:
72aa8f7f6b42d0da70203665fb6ab82039c94758f08dc84f558f5806a8efb054  R04_Operational_Manuscript_v2.tex
ae787c1711f4cbb9d98cff3c829bc577693838ccf7b012fe9e69587cb367bce8  R04_Operational_Manuscript_v2.pdf
