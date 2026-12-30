# Counting positroid tiles by bitonic permutations

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H004.pdf) · [LaTeX source](H004-TeX.zip) · [Lean project](Harvard004.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791278) · [PDF](Published_Scoped_Edition/H004.pdf) · [LaTeX](Published_Scoped_Edition/H004.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H004-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Is there an explicit combinatorial count of the number of tiles in any tiling of a full-dimensional positroid polytope?

Matteo Parisi, Melissa Sherman-Bennett, Ran Tessler and Lauren Williams, [The Magic Number Conjecture for the m=2 amplituhedron and Parke–Taylor identities](https://arxiv.org/pdf/2404.03026v2#page=25), Section 5, Question 5.16, p. 25, version 2.

## Answer

Yes. Count k-subsets of {2,…,n−1} whose bitonic cyclic word passes n basis tests. The accepted words give exactly one simplex per tile in every tiling, with no choice of a subdivision required.

## Scope of verification

Lean proves the minimum-exponent criterion, sign calculation and passage from the normalized finite sum identity to the cardinality of the zero-defect words. The original tile identity is an input. The descent correspondence and basis test are given in the manuscript. The included program checks the classification through n = 9.

The main declaration is \`BitonicCount.count\`. This distribution includes 9 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The original paper proves invariance and states Question 5.16 for the general positroid polytope. This proof uses its Proposition 5.4. Searches by question number, authors, beta invariant, series-parallel subdivisions and unimodal or bitonic cycles did not turn up a prior answer by this basis test. No claim of priority for related matroid valuation identities is intended.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
