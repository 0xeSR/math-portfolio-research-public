# Sergi Elizalde · Research collection
[← Dartmouth College](../README.md) · [Portfolio](../../README.md) · [Zenodo register](../../ADDITIONAL_ZENODO_REGISTER.csv)

**3 primary PDFs · 2 public Zenodo papers · 1 unpublished.**

**3 complete written answers · 0 partial resolutions · 0 related research · 3 manuscripts**

Classification follows the supplied written answers. Private working drafts; Lean Yes links to accompanying reported checked material, not a fresh toolchain replay or peer review.

| ID | Research problem | Answer status | Lean verified | Manuscript | Zenodo DOI |
| :--- | :--- | :--- | :---: | :---: | :---: |
| **DA-ELI-01** | [Optimal replies in permutation Penney’s game](Penney_Game) | Complete resolution | [✅ Supporting checks](Penney_Game/Lean_Verification/DA-ELI-01_Penney_Lean_Verification_All_Six_K3.zip) | [Paper](Penney_Game/best_reply_penney.pdf) | [10.5281/zenodo.25733556](https://doi.org/10.5281/zenodo.25733556) |
| **DA-ELI-02** | [Real zeros of inverse-descent and inverse-peak polynomials](Real_Zeros) | Complete resolution | [✅ Supporting checks](Real_Zeros/Lean_Verification/DA-ELI-02_Lean_Source_and_Verification.zip) | [Paper](Real_Zeros/conjecture57.pdf) | [10.5281/zenodo.25733568](https://doi.org/10.5281/zenodo.25733568) |
| **DA-ELI-Q106** | [Restriction of Schur-positive geometric grid classes](Grid_Restriction/README.md) | Complete resolution | [✅ Yes](Grid_Restriction/Lean_Source_and_Verification.zip) | [Paper](Grid_Restriction/DA-ELI-Q106.pdf) | — |

## Evidence and scope

- **DA-ELI-01:** arXiv:2404.06585 Problem 6.2; written proof with finite computation.
- **DA-ELI-02:** arXiv:2209.12436 Conjecture 5.7; computer-assisted written proof.

## New Lean verification supplements

These checked supplements are in both the private repository and the latest public Zenodo versions. The table uses stable concept DOIs that resolve to the latest version; the original version-specific DOIs remain valid and are preserved in the register. Full written theorem claims are not represented as end-to-end Lean.

- **DA-ELI-01:** Fresh strict/kernel replay of signed-cluster recurrence, rank insertion, and all six length-three starting patterns against all five replies, 30 actual horizon-12 rank DP certificates and 24 strict comparisons; arbitrary-k and IID probability realization remain written. [Source and verification](Penney_Game/Lean_Verification/DA-ELI-01_Penney_Lean_Verification_All_Six_K3.zip).
- **DA-ELI-02:** Fresh strict/kernel replay of exhaustive enumeration, 93 exact finite sign certificates for n≤5, checker soundness and finite tail/peak-substitution inequalities; full all-length analytic and IVT bridge remain written. [Source and verification](Real_Zeros/Lean_Verification/DA-ELI-02_Lean_Source_and_Verification.zip).

- **DA-ELI-Q106:** Exact finite counterexample to source Q10.6 (same as earlier FPSAC Q6.7); original geometry and standard Schur interpretation written; finite certificates and supplied independent replay preserved.
