# Large atoms force a common permutation weight

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V005.pdf) · [LaTeX source](V005-TeX.zip) · [Lean project](Vu005.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791348) · [PDF](Published_Scoped_Edition/V005.pdf) · [LaTeX](Published_Scoped_Edition/V005.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V005-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

If a random permutation dot product has an atom of order 1/n for distinct scores, must most of the weights be zero?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=52), Section 12.1, first bullet, page 52, version 2.

## Answer

A literal zero requirement is false even after mean centering. After translation, all but O(c⁻²) weights vanish whenever the maximum atom is at least c/n. A uniform upper bound of order 1/(n√m) holds when m entries differ from a most frequent value. This order is attained for each m from one to n/2.

## Scope of verification

Lean proves the literal counterexample for every n at least two, including the atom law under the uniform distribution on actual permutations. It checks the unequal-pair lower bound, power comparison and inverse bound from the upper estimate. The characteristic-function argument and order-sharp examples are proved in the manuscript.

The main declaration is \`RareWeights.literalFailure\`. This distribution includes 11 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The first item of Section 12.1 explicitly proposes an inverse result about zeros. Hunter, Pohoata and Zhu use the multiplicity profile in Theorem 1.2, allowing a subpolynomial loss. Berger and coauthors give the independent-draw bound in Lemma 1.7. Searches did not reveal an earlier uniform O(c⁻²) inverse theorem for this question.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
