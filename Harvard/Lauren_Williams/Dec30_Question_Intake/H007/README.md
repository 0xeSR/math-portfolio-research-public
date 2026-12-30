# A subset formula at a closed right boundary

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H007.pdf) · [LaTeX source](H007-TeX.zip) · [Lean project](Harvard007.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791298) · [PDF](Published_Scoped_Edition/H007.pdf) · [LaTeX](Published_Scoped_Edition/H007.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H007-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For a given diagonal word, what is an explicit formula for its weight polynomial when delta is zero?

Sylvie Corteel, Richard Stanley, Dennis Stanton and Lauren Williams, [Formulae for Askey–Wilson moments and enumeration of staircase tableaux](https://arxiv.org/pdf/1007.5174v2#page=26), Problem 5.3 on p. 26, with the recurrence in Theorem 4.8 on p. 22.

## Answer

Sum over subsets of the white positions. Each selected position advances the affine node x to qx+β. The factors at all other positions depend only on the number of selected letters to their right. A finite interpolation identity covers singular values. This is the separately numbered special case of Problem 5.2.

## Scope of verification

Lean derives the complete subset sum over a field from Theorem 4.8 at generic parameters. It verifies uniqueness, both boundaries, the exchange relation and the mask expansion for every word. The published tableau recurrence is the input. The polynomial extension and singular-value interpolation are in the manuscript.

The main declaration is \`WhiteSubsets.subsetFormula\`. This distribution includes 12 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

This is a separately numbered specialization of Problem 5.2, covered also by the more general height formula in this collection. Here there is an independent solution from the bulk and boundary relations with two choices per white letter. Existing recurrence, insertion and restricted-parameter results were located. No earlier closed solution of this request was found.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
