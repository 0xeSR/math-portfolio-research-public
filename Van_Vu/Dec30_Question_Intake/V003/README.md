# The sharp maximum atom of a permutation dot product

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V003.pdf) · [LaTeX source](V003-TeX.zip) · [Lean project](Vu003.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791322) · [PDF](Published_Scoped_Edition/V003.pdf) · [LaTeX](Published_Scoped_Edition/V003.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V003-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

When both lists have pairwise distinct real entries, can the logarithmic factor in the point-mass estimate of Corollary 3.3 be removed?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=52), Section 12.1, second bullet, page 52, referring to Corollary 3.3 on page 11, version 2.

## Answer

Yes. The maximum point probability is at most (12/√(2π) + o(1)) n^(-5/2), attained asymptotically by the two consecutive lists. This also answers the sharper Hunter–Pohoata–Zhu conjecture. Both conclusions count as one Vu item.

## Scope of verification

Lean verifies the dense product packing theorem and progression growth for arbitrary finite real sets, and converts the progression-size bound supplied by the cited inverse theorem into the log-free estimate. It checks the rescaling and variance arithmetic. The external inverse theorem, analytic local limit, limiting constant and stability proof are in the paper.

The main declaration is \`RectanglePacking.pointBound\`. This distribution includes 13 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Do and coauthors ask for removal of the logarithm. Hunter, Pohoata and Zhu ask for a sharp constant. Pohoata’s Lemma 5.1 uses a gap and a diameter for complete product sets to study support size. Carpenter, Defant and Kravitz likewise study support size. Searches by authors, conjectures and arXiv identifiers found no earlier log-free atom estimate or derivation of the sharp constant.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
