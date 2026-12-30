# An obstruction to anti-concentration on a partially prescribed grid

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V001.pdf) · [LaTeX source](V001-TeX.zip) · [Lean project](Vu001.zip)

**Published principal formal edition:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25788993) · [PDF](Principal_Lean_Edition/V001.pdf) · [Lean sources and replay](Principal_Lean_Edition/V001-Lean-Source-and-Verification.zip). The published edition excludes the two prose refinements. Fresh trust-zero Lean 4.34.1 and independent kernel replay passed.

## Question

After retaining centering and unit Euclidean norm, can the entry-difference restriction be removed from Theorem 2.6 for partially prescribed sequences?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=52), Section 12.1, fourth bullet, page 52, version 2.

## Answer

No. With half the grid prescribed and all scores in the unit interval, the probability of the radius 1/n window about zero is at least one half. Strictly increasing scores also give the obstruction. A logarithmic family shows why the order of the weight cutoff is necessary.

## Scope of verification

Lean verifies the original probability inequality fails for arbitrarily large n and every implied constant. It uses actual permutations, prescribed grid coordinates, the squared norm, centering and the finite probability. The strictly increasing and logarithmic-support refinements are proved in prose.

The main declaration is \`PartialGrid.counterexamples\`. This distribution includes 12 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Theorem 2.6 imposes the weight condition. Remark 6.2 gives an obstruction to a method, and Section 12.1 explicitly asks about removal in the theorem itself. Berger, Berkowitz, Devlin and Vu use a separation hypothesis on the score vector (arXiv:2601.04384). I found no earlier counterexample to the stated removal in the searches recorded here. The full-grid Problem 2.4 is distinct.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
