# The dynamical spin commutant and its possible coproducts

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y002.pdf) · [LaTeX source](Y002-TeX.zip) · [Lean project](Yale002.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791411) · [PDF](Published_Scoped_Edition/Y002.pdf) · [LaTeX](Published_Scoped_Edition/Y002.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y002-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Does the abelian commutant for dynamical SU(2) have the Hopf algebra structure discussed for the infinite chain?

Yahui Li, Frank Pollmann, Nicholas Read and Pablo Sala, [Highly entangled stationary states from strong symmetries](https://arxiv.org/pdf/2406.08567v3#page=11), Section V.B, end of the discussion immediately before subsection C on page 11, with Section III and Appendix B, version 3.

## Answer

No for the algebraic inverse limit. No coproduct on the whole commutant, even into the completed tensor product, represents the physical chain cut. Abstract completed structures unrelated to that cut do exist. The paper also identifies the largest compatible algebra.

## Scope of verification

Lean proves using Mathlib’s HopfAlgebra class that over any characteristic-zero field no commutative Hopf algebra is algebra-isomorphic to the full sequence algebra. It checks the character, matrix-rank and two-site obstructions. The commutant identification, inverse-limit passage and classification of the compatible subalgebras are given in the manuscript.

The main declaration is \`InfiniteSectors.noHopf\`. This distribution includes 9 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Moudgalya and Motrunich identify the finite commutant in their Eq. (12). Li and coauthors explicitly leave the Hopf question open. Read and Saleur motivate the chain-cut criterion in a different model. I found no resolution of this dynamical SU(2) question in the later literature searched. The theory of representative functions and the distinction between algebraic and completed tensor products are classical.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
