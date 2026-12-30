# Uniqueness of the ground-state pair in a one-dimensional Gaussian spin glass

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y008.pdf) · [LaTeX source](Y008-TeX.zip) · [Lean project](Yale008.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791509) · [PDF](Published_Scoped_Edition/Y008.pdf) · [LaTeX](Published_Scoped_Edition/Y008.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y008-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For independent centered Gaussian couplings of standard deviation |i−j|⁻ˢ on the line, do both regulated rung energies converge almost surely for ground states for every s > 1, making the ground-state metastate trivial and unique?

Nicholas Read, [Triviality of the ground-state metastate in long-range Ising spin glasses in one dimension](https://arxiv.org/pdf/1709.05270v3#page=11), Section IV.B, p. 11, extending the conclusion of Proposition 5 on ground states. Rungs are defined in (20) and (21) on p. 6..

## Answer

The proposed proof gives a single pair of infinite-volume ground states related by global spin reversal for every exponent above one. Both regulated sums converge at all cuts, simultaneously for all ground states. The argument permits nonstationary variances comparable to the power law and gives a quantitative dyadic tail bound.

## Scope of verification

Lean checks the block metric and covering transfer, optimization and scale estimates, the strip iteration, almost-sure convergence from summable expectations, the weak-cut probability bound and the deterministic rigidity argument. The stochastic comparison, independence constructions, model-specific bounds and connection of the modules are proved in the manuscript. This is a partial formalization.

The main declaration is \`StripBound.uniform\`. This distribution includes 36 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Read obtains the metastate statement above 3/2 using a supremum over arbitrary spin configurations and predicts the extension above 1 for ground states. Searches for subsequent proofs of rung convergence or uniqueness for the power-law Gaussian model found none. Pei's stationary one-sample result concerns nearest-neighbor interactions. Here the proof works directly with every ground state, including nonstationary selections.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
