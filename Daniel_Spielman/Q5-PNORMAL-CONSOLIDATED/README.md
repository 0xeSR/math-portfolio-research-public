# Spielman–Teng Open Question 5 — randomized p-normal Gaussian elimination
**Partial resolution of one printed research question; three clauses addressed, partial progress on the Gaussian-smoothed third.**

Exact deterministic fixed-p worst-case growth: infinite already for dimension 2 when 0<p<2; sharp exponential order in n when p≥2 (explicit finite bounds). No fixed p gives polynomial worst-case expectation. Actual Gaussian exponential stability fails for every p>0. In the exact centered 2×2 Gaussian law, even the source row-product growth expectation is infinite when 0<p≤1. The third clause remains open as to optimal Gaussian-smoothed dimension and noise dependence for p>1. Relevant historical written conditional/qualified bounds are not reclassified as verified.
- One source question, four clauses; no duplicate counts for GE-PNORMAL, GEPNORMALEXPTAIL, GE-PNORMAL-MOMENT-THRESHOLD.
- Four-page consolidated A4 manuscript; source-only archive, 24 strict Lean modules in two closures independently kernel checked at their final endpoints.
- Principal endpoints: PNormalUpper.fixed_p_expected_exponential_lower_all; PNormalUpper.expectedGrowth_bound; PNormal.unbounded_two; GEProductRecovery.pnormal_product_exponential_stability_false; GEProductRecovery.pnormal_product_tail_strong; GEProductRecovery.pnormal_actual_growth_lintegral_top.

**Zenodo preprint:** [10.5281/zenodo.25792876](https://doi.org/10.5281/zenodo.25792876).
