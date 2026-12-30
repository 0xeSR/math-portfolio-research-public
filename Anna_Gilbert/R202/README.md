# Mean slimness and additive tree fitting

**Research record R202** · Yale research correspondence · Anna C. Gilbert

Faculty research matches: Anna C. Gilbert

**Research target.** Bounded average slimness with arbitrarily large mean additive tree-fitting error, weighted and uniform unweighted samples

[Read the paper](Manuscript/R202_Bounded_mean_slimness_and_linear_mean_tree_fitting_error.pdf) · **[Prior Zenodo edition (DOI 10.5281/zenodo.25733485)](https://doi.org/10.5281/zenodo.25733485)** · [Revised GitHub source and verification package](Published_Verification/R202_Lean_Source_and_Verification.zip)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Subsequent proof development](latest_post_master/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Gilbert Q7 · Complete affirmative smaller-than-cubic total fitting error answer via Yim’s September 2026 literature, plus original lower bounds ruling out dimension-free mean error.

Actual marked ladder, arbitrary weighted target tree and full-support replay; new uniform unweighted clone-distance error/count transfer, exact original edge enumeration and quantitative ambient counts, 21 named Lean declarations strictly/kernel root replayed. Full unweighted subdivision shortest-path/height geometry written. No multiplicative distortion claim; original convention is additive ℓ1.

## Formal verification and reproducibility

**Formal result:** ACTUAL MARKED LADDER AND UNIFORM CLONE COUNT TRANSFER

Literal finite weighted ladder, geodesic/shortest paths, marked-point bounded mean slimness and linear additive tree-fit error; fresh strict+kernel.

**Assumptions and remaining formalization:** Broader unweighted all-vertices Ω(n^1/5) extension remains written; original pinned Mathlib replay. No multiplicative distortion claim.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Actual marked ladder, arbitrary weighted target tree and full-support replay; new uniform unweighted clone-distance error/count transfer, exact original edge enumeration and quantitative ambient counts, 21 named Lean declarations strictly/kernel root replayed. Full unweighted subdivision shortest-path/height geometry written. No multiplicative distortion claim; original convention is additive ℓ1.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.

## December 30 corrected source scope and strengthened result

The source's O(m³) benchmark is total unordered-pair ℓ1 error, not normalized mean. Yim's September 2026 theorem (arXiv:2609.18023v3, Thm 2.2) gives an affirmative O(m^(8/3)) total error bound for connected unweighted graphs of bounded mean slimness or minsize, by the Gromov-product/root-depth transfer proved in this revision. This upper bound is credited to prior literature. The original unweighted lower bound Ω(m^(1/5)) for normalized mean rules out dimension-free error; the optimal unweighted exponent is not settled. A new weighted discrete uniform-all-vertices construction has normalized mean slimness ≤6 and total unordered error ≥(m−2)³/2; this separate weighted result is not transferred to the unweighted model.

The supplemental Lean 4.37 source checks actual weighted shortest walks, interval slimness, exact marked-distance transfer, cubic lower bound, and the root-depth clamp algebra. It does not formalize the cited external quantitative fitting theorem. See SOURCE_SCOPE_AUDIT.md for the exact source and verification boundary.
