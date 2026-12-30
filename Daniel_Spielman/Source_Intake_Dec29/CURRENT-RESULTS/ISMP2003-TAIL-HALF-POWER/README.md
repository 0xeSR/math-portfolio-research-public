# ISMP2003-tail: Gaussian termination threshold, exponent 1/2

**Question.** Improve the one-third exponent in the unconditional small-threshold probability in Lemma 6.5, Section 9, of Spielman and Teng, *Smoothed Analysis of Interior-Point Algorithms: Termination*. See [the original](https://arxiv.org/abs/cs/0301019), [the manuscript](manuscript/MANUSCRIPT.pdf), and the [prior-work comparison](manuscript/PRIOR-WORK.md).

**Result.** Write N=(‖A‖op+3)^7 (1+‖x*‖₂+‖y*‖₂)^4. For the actual max/≤ linear program, independently Gaussian entries of A,b,c with arbitrary centers and common variance σ²>0, and ε>0, the normalized failure probability is bounded by
```
Pr[δ N ≤ ε] ≤ (10/√π)(m+n)(1+mn)√ε/σ.
```
No conditioning on the realized status, active set or basis is used. This trades a dimension polynomial for the improved exponent; it is not a claim of optimality, priority or an improvement to every dimension dependence. The stronger arbitrary-independent-matrix law is in LPSourceTail.

**What the Lean endpoint says.** `LPLine.verified_gaussian_source` (source/LPVerifiedEndpoint.lean) uses variance v=σ², densityCap(v)=1/√(2πv), dimFactor=1+mn, and card(Index)=m+n. It bounds the literal independently Gaussian law by card(Index)·densityCap(v)·(10√2·dimFactor)·√ε. The manuscript inequality is exactly this arithmetic simplification. The normalization is implemented as δ≤ε/N with N>0, not with scores scaled by individual row norms.

- `LPLine.isSelection` takes exactly n of the actual primal coordinates and slacks, with all selected entries no larger than unselected entries. `trueSet` combines primal zero coordinates and positive dual coordinates. All admissible tie choices are tested, so no arbitrary ordering or tie-selection assumption is necessary.
- `LPLine.delta_characterization` proves the exact safe-threshold property for the infimum of bad gaps. `bounded_iff_cert` proves that feasibility with bounded objective is equivalent to a primal/dual feasible equal-value pair. `delta_infinite_outside_source_status` sets δ=∞ in both remaining statuses, by proof rather than assumption.
- `LPLine.nonunique_null`, `rankEx_null`, and `generic_counts` prove, rather than assume, the generic data properties used for the comparison. Extra primal–dual pairs, if any, are quantified universally in the safety definition; generic dual uniqueness also follows by applying the primal argument to the dual.
- `LPLine.sourceDelta_measurable` and `sourceEvent_measurable` establish Borel measurability. `rawTube`, `tiny_mass`, `down_mass`, and `up_mass` prove the actual Gaussian fiber estimates and product integration.
- The included SpielmanISMPDegenerate* provider sources supply attained maxima and nonnegative KKT multipliers for arbitrary bounded feasible LPs. No former conditional TailImprove* theorem, unproved anti-concentration input, or strong-duality axiom is used.

**Reproduce.** Pinned Lean 4.29.0-rc4, commit 95583d74bd14ff8cc2b789347d15dfdad1259f97; mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1. Point LEAN and MATHLIB_LEAN_PATH at a matching installed toolchain or run toolchain/restore-pinned.sh. Then run `./VERIFY.sh`. This replays all 28 local sources topologically from an empty temporary olean directory, using the pinned mathlib; no prebuilt local object files are included. See verification/CLEAN-REPLAY.txt and per-source logs in verification/clean-replay/. The delivered source, manuscript, QA pages and proof logs are covered by SHA256SUMS.

**Manuscript.** Four A4 pages, Latin Modern fonts embedded, with source, AI assistance disclosure, and page previews in manuscript/qa.
