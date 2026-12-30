# SA-C24 — Minimum singular-value gaps
Complete answer to Spielman–Teng Conjecture 24, author PDF p.57, https://www.cs.yale.edu/homes/spielman/PAPERS/focmSmoothed.pdf#page=57. In the intended 0<σ≤1 regime, actual sorted adjacent relative singular gap probability ≤72171 n⁷/(σ√x) (x>1), and a stronger all-pairs bound also holds. The statement does not explicitly say σ≤1; neighboring results do make that restriction. The literal arbitrary-noise bound is false and corrected by max(1,σ)/σ. This is one source conjecture with two interpretations, not two counts.
- 30 strict Lean modules and independent final kernel verification.
- Principal endpoints: C24Recovered.conjecture24_sorted_small_noise, sorted_pair_all_noise_D, sorted_adjacent_all_noise, conjecture24_printed_false, actual_full_rank, sortedAdjacentGap_measurable, sortedPairGap_measurable.
- Exact actual independent Gaussian entries, sorted spectrum, positive denominator almost surely, Borel pair/adjacent events, corrected all-noise bound, and formal negation of literal printed quantifiers.
- Historical SA-C24 reconstruction (not new source ID, no priority claim); includes manuscript, TeX and source-only Lean archive.

**Zenodo preprint:** [10.5281/zenodo.25792858](https://doi.org/10.5281/zenodo.25792858).
