# Minimum antiperiodic textures on a complex quadric

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y004.pdf) · [LaTeX source](Y004-TeX.zip) · [Lean project](Yale004.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791429) · [PDF](Published_Scoped_Edition/Y004.pdf) · [LaTeX](Published_Scoped_Edition/Y004.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y004-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Is the fundamental group of the minimum-energy antiperiodic texture space always the center C of the simply connected spin group modulo 2C?

Nicholas Read and Hubert Saleur, [Nonlinear sigma models, antiperiodic boundary conditions, spin chains, and 't Hooft anomalies](https://arxiv.org/pdf/2606.07041v1#page=85), Appendix D, p. 85, first prediction for the collective-coordinate space, with the vector targets on p. 69.

## Answer

No. For the vector target of Spin(4r), r at least two, the texture space is the projective Stiefel manifold of orthonormal three-frames, with fundamental group of order two. The proposed center quotient has order four. The computation concerns parametrized minima with variable endpoints.

## Scope of verification

Lean verifies the four-index Plücker identity and its polarization, the common-direction calculation, the sign ambiguity and the two-versus-four cardinality check. The homogeneous-space identification, metric and covering-space computations are in the manuscript.

The main declaration is \`QuadricPaths.commonDirection\`. This distribution includes 6 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The source states the prediction for general targets and works out some unitary examples. The topology of projective Stiefel manifolds is classical. The new point here is the identification of this minimum-energy family and comparison to the specified center. Searches for corrections and later answers did not yield an earlier resolution.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
