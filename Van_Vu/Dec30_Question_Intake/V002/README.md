# A Gaussian window bound for arbitrary permutation weights

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V002.pdf) · [LaTeX source](V002-TeX.zip) · [Lean project](Vu002.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791316) · [PDF](Published_Scoped_Edition/V002.pdf) · [LaTeX](Published_Scoped_Edition/V002.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V002-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For a uniform permutation of the full grid i/n, can the radius 1/n concentration bound be made sub-Gaussian in its center for every centered unit weight vector?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=7), Problem 2.4, page 7, with Corollary 2.7 on page 8, version 2.

## Answer

Yes. A finite-sample estimate with occupancy factor B/n and Gaussian decay holds for every score vector of positive range, at every window radius no larger than the range. This removes Condition 2.5 in the full-grid problem. It also removes the square root logarithmic loss in the separated-score concentration bound.

## Scope of verification

Lean proves the clipped swap inequality, the exact transposition identity, summation by parts and the weighted quadratic window estimate over the full symmetric group. It checks the permutation second moment, the insertion charges and slot bound, recentering, the edge estimate, exponential absorption and combination of estimates. The martingale proof, ordering of blocks and application of the finite estimates are mathematical arguments in the paper.

The main declaration is \`SwapWindow.energySquare\`. This distribution includes 18 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Söze obtained exponential decay. Do and coauthors describe a sub-Gaussian result in their abstract, but Corollary 2.7 requires Condition 2.5. Berger, Berkowitz, Devlin and Vu give a bound with a square root logarithmic term in Corollary 1.6. Searches by question, author, title and identifier did not locate the unrestricted Gaussian window theorem. The negative result for partially prescribed grids is a separate question in Section 12.1.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
