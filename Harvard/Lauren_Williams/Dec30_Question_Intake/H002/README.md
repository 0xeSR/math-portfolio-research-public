# A cycle formula for the staircase tableau weight

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H002.pdf) · [LaTeX source](H002-TeX.zip) · [Lean project](Harvard002.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791276) · [PDF](Published_Scoped_Edition/H002.pdf) · [LaTeX](Published_Scoped_Edition/H002.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H002-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Under the authors’ specified bijection, what statistic of a doubly signed permutation gives the exponent of q?

Sylvie Corteel, Richard Stanley, Dennis Stanton and Lauren Williams, [Formulae for Askey–Wilson moments and enumeration of staircase tableaux](https://arxiv.org/pdf/1007.5174v2#page=26), Section 5, Problem 5.4, page 26, version 2.

## Answer

Two forward orbit extrema and the signs determine a sum over column gaps and row endpoints. It equals the required exponent for every size and can be evaluated in O(n log n) time without reconstructing a tableau.

## Scope of verification

Lean verifies the stopped-orbit threshold identities under a cycle splice, the terminal sign rules, the local contribution and its sum over any finite collection of blanks. The forest interpretation and efficient gap summation are proved in the paper. The independent enumeration checks all 129,444 tableaux of sizes one through five.

The main declaration is \`CycleStatistic.exponent\`. This distribution includes 7 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The original paper asks for the statistic under its own map. Aval, Boussicault and Dasse-Hartaut develop another insertion construction and answer Problem 5.8. The targeted searches found no earlier sign statistic for this specific map. Problems 5.4 and 5.5 have a common underlying correspondence.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
