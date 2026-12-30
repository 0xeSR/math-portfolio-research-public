# The ground multiplet of the antiperiodic Grassmannian rotor

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y006.pdf) · [LaTeX source](Y006-TeX.zip) · [Lean project](Yale006.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791486) · [PDF](Published_Scoped_Edition/Y006.pdf) · [LaTeX](Published_Scoped_Edition/Y006.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y006-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Is the lowest collective-coordinate multiplet of the spatially antiperiodic complex Grassmannian for SU(2m), with angle π, always a middle exterior power? How are its copies split?

Nicholas Read and Hubert Saleur, [Nonlinear sigma models, antiperiodic boundary conditions, spin chains, and 't Hooft anomalies](https://arxiv.org/pdf/2606.07041v1#page=100), Appendix D, p. 100, prediction after (88) about the lowest-energy states at odd angle and the splitting of the multiplicity.

## Answer

Yes. For the kinetic operator induced by the sigma-model action, the only lowest type is the middle exterior power. Its m+1 copies have energies m² + m/4 − j(m−j) in Casimir units, for 0 ≤ j ≤ m. The bottom occurs once for even m and twice for odd m. This concerns the collective rotor.

## Scope of verification

Lean verifies the all-rank strict energy comparison from weight dominance in two coordinate orders, including the minimum of the shifted weight functional and both parity cases of the extremum. The kinetic metric, group theory supplying the weights, and branching multiplicities are established in the paper.

The main declaration is \`RotorBound.energySeparation\`. This distribution includes 13 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The source computes the number of copies and the SU(2) example. It predicts the general ground type. Searches on the paper and the specific homogeneous rotor found no general energy comparison or formula for this splitting. A spectrum on the original Grassmannian would refer to a different manifold.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
