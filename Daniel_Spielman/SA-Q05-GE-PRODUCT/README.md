# SA-Q05-GE-PRODUCT — joint Gaussian growth-tail conjecture

Sankar–Spielman–Teng, *Smoothed analysis of condition numbers and growth factors of matrices*, Conjecture 2 in revised preprint §5 (https://arxiv.org/pdf/cs/0310022#page=20). Already for independent standard normal entries in a real 2×2 matrix, a small nonzero first pivot drives both actual unpivoted triangular factor growths simultaneously. The exact joint product tail has a positive lower bound C x^(−1/2) for every x≥1; hence no fixed exponents c1,c2 satisfy the proposed bound 2^c1(log x)^c2/x. This is a counterexample within the exact normalized-center Gaussian model and legal nonzero pivots, not pivoted elimination or an exact asymptotic equivalent.

- Source ID `SAQ05GEPRODUCT` / historical package `GE-product-tail-counterexample` (one result).
- Manuscript: `SA-Q05-GE-PRODUCT.pdf` / `.tex`.
- Formal proof: `Lean_Source_and_Verification.zip`.
- Principal endpoint: `GEProductRecovery.conjecture2_false`, with `tail_mass`, `tailSet_measurable`, `LU_exact`, `inverse_actual`.
- Fresh strict replay all nine modules and independent final kernel accepted; standard axioms only.

Earlier individual-factor results and exact source are credited; global priority is not certified.

**Zenodo preprint:** [10.5281/zenodo.25792800](https://doi.org/10.5281/zenodo.25792800).
