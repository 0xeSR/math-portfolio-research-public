# Transition values and flexibility in one-dimensional Gaussian spin glasses

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y009.pdf) · [LaTeX source](Y009-TeX.zip) · [Lean project](Yale009.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791514) · [PDF](Published_Scoped_Edition/Y009.pdf) · [LaTeX](Published_Scoped_Edition/Y009.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y009-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For decay exponent between one half and one, do the width exponents of the transition value and flexibility of a bond both vanish as its length grows?

Nicholas Read, [Triviality of the ground-state metastate in long-range Ising spin glasses in one dimension](https://arxiv.org/pdf/1709.05270v3#page=13), Section IV.B on p. 13, prediction of zero exponents for the transition value and flexibility below one. Definitions (28)–(29) and discussion (38)–(46)..

## Answer

Both exponents are zero for 1/2 < σ ≤ 1. The proposed proof gives uniform interval bounds, covariance r^(−2σ+o(1)) and transfer to the limiting excitation laws. It gives the stiffness exponent at σ = 1 and bounds elsewhere. The stiffness law on the open interval 1 < σ < 2 remains a separate question.

## Scope of verification

Lean verifies the mixed-block witness and overlap, the odd-triangle obstruction, the one-dimensional Gaussian integration identity on affine pieces, slope-jump estimates, the passage from interval mass to a variance bound and the scale calculations. The probability bounds and their application to the model are assembled in the manuscript.

The main declaration is \`GaussianPieces.intervalPiece\`. This distribution includes 18 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Read gives an upper bound on the transition exponent and predicts both exponents are zero below one. This question concerns local constrained energies in the nonsummable range, distinct from the summable-range rung problem. Searches located other work on short-range critical droplets and nearest-neighbor changes, but no earlier proof of this long-range prediction.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
