# Persi Diaconis · Research collection

[← Stanford University](../README.md) · [Portfolio](../../README.md) · [Zenodo register](../../ADDITIONAL_ZENODO_REGISTER.csv)

**7 indexed manuscripts · 7 public Zenodo papers.**

**7 complete written answer editions · 0 partial resolutions · 0 related research**

| ID | Research problem | Answer status | Lean verified | Manuscript | Zenodo DOI |
| :--- | :--- | :--- | :---: | :---: | :---: |
| **ST-DIA-04** | [A quartic separation counterexample to Diaconis’s 1997 conjecture](Quartic_Separation/README.md) | Complete resolution | [✅ Yes](Quartic_Separation/Lean_Source_and_Verification.zip) | [Paper](Quartic_Separation/ST-DIA-04.pdf) | [10.5281/zenodo.25792606](https://doi.org/10.5281/zenodo.25792606) |
| **ST-DIA-05** | [An explicit third generator speeding up the forward shift-or-swap shuffle](Shift_Or_Swap_Speedup/README.md) | Complete resolution | [✅ Yes](Shift_Or_Swap_Speedup/Lean_Source_and_Verification.zip) | [Paper](Shift_Or_Swap_Speedup/ST-DIA-05.pdf) | [10.5281/zenodo.25746443](https://doi.org/10.5281/zenodo.25746443) |
| **ST-DIA-01** | [Optimal card guessing after a known number of top-to-random shuffles](Top_Random_Complete_Feedback/README.md) | Complete resolution | [Yes (historical principal)](Top_Random_Complete_Feedback/Lean_Source_and_Verification.zip) | [Paper](Top_Random_Complete_Feedback/ST-DIA-01.pdf) | [10.5281/zenodo.25793116](https://doi.org/10.5281/zenodo.25793116) |
| **ST-DIA-02** | [An exact polynomial-time guessing strategy after a known number of riffle shuffles](Riffle_Complete_Feedback/README.md) | Complete resolution | [Yes (historical principal)](Riffle_Complete_Feedback/Lean_Source_and_Verification.zip) | [Paper](Riffle_Complete_Feedback/ST-DIA-02.pdf) | [10.5281/zenodo.25793159](https://doi.org/10.5281/zenodo.25793159) |
| **ST-DIA-03** | [The GSR riffle shuffle does not minimize repeated-shuffle distance to uniform](GSR_Convolution_Optimality/README.md) | Complete resolution | [Yes (historical principal)](GSR_Convolution_Optimality/Lean_Source_and_Verification.zip) | [Paper](GSR_Convolution_Optimality/ST-DIA-03.pdf) | [10.5281/zenodo.25793157](https://doi.org/10.5281/zenodo.25793157) |
| **ST-DIA-06** | [Explicit binary generators attaining the entropic cutoff](Explicit_Entropy_Cutoff/README.md) | Complete resolution | [Yes (historical principal)](Explicit_Entropy_Cutoff/Lean_Source_and_Verification.zip) | [Paper](Explicit_Entropy_Cutoff/ST-DIA-06.pdf) | [10.5281/zenodo.25793117](https://doi.org/10.5281/zenodo.25793117) |
| **ST-DIA-07** | [Sharp fastest-basis cutoff for the square-and-add walk](Square_Add_Fastest_Basis/README.md) | Complete resolution | [Yes (historical principal)](Square_Add_Fastest_Basis/ST-DIA-07-Lean-Source-and-Verification.zip) | [Paper](Square_Add_Fastest_Basis/ST-DIA-07.pdf) | [10.5281/zenodo.25750694](https://doi.org/10.5281/zenodo.25750694) |

## Evidence and scope

Complete negative answer to fixed-size equally weighted generating-set total-separation Conjecture 2.7.8 of Igor Pak’s 1997 thesis, attributed to Diaconis. Explicit four-move generating shuffle and exact finite quartic separation partial-sum lower bound along n=128l+1. Twelve original Lean 4.19 modules with two supplied isolated trust-zero logs, exact source hashes and standard axioms; principal actual separation theorem, not newly replayed. Separate classical quarter-TV lower bound written; arbitrary transposition Problem 75 and cutoff not fully solved. No priority assertion.

Complete written affirmative answer to Diaconis 2013 Q3 concrete odd n≥7 adjacent-transposition/full-cycle forward shuffle: explicit third generator, TV bound uniform over starting permutations O(n²(log n)³), eventual o(n³). All 21 modules passed fresh pinned strict Lean 4.29; both principal modules independently passed kernel validation. Original source and historical receipts retained. No optimal arbitrary-group or cutoff claim; prior credited.

Three recovered shuffle manuscripts are now indexed above. ST-DIA-01 and ST-DIA-02 are distinct variants of the same numbered 2003 Question 8; they are separate papers, not two different numbered questions. Fresh Lean replay is pending.

ST-DIA-06 answers the explicit binary N=2n portion of 2013 Question 1; distinct from the 2013 Q3 shuffle. Historical full principal receipts, fresh replay pending.

ST-DIA-07: Diaconis–He–Isaacs (arXiv:2008.11253) p.3 binary finite-field basis-dependence question. Sharp fastest mixing scale 2d/log₂d, random ordered basis attains in probability and universal lower bound for every basis. Actual principal Lean endpoints fastest_upper, fastest_lower, random_basis_tail, min_basis_upper; 21 exact source modules in two supplied isolated Lean4.19 trust-zero receipts, all hashes matched, 33 standard-only axiom reports each; no fresh replay on this intake. Known worst scale credited; not odd-prime or individual-basis classification.
