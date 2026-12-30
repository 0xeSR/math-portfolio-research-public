# The central character of antiperiodic textures

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y005.pdf) · [LaTeX source](Y005-TeX.zip) · [Lean project](Yale005.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791433) · [PDF](Published_Scoped_Edition/Y005.pdf) · [LaTeX](Published_Scoped_Edition/Y005.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y005-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For all the self-dual coherent-state targets, must the representations occurring with antiperiodic spatial boundary conditions have the central character of the spin?

Nicholas Read and Hubert Saleur, [Nonlinear sigma models, antiperiodic boundary conditions, spin chains, and 't Hooft anomalies](https://arxiv.org/pdf/2606.07041v1#page=85), Appendix D, p. 85, representation prediction and its generalization left open at the end of p. 94.

## Answer

Yes. The sign cover of normalized parallel lifts realizes the capped-cylinder phase. Its stabilizer character is the scalar on the initial coherent line, giving a multiplicity formula on every orbit and the claimed central character on the whole space.

## Scope of verification

Lean proves existence and uniqueness up to sign for the phase equation, the stabilizer and odd-function selection rules, the twice-shift identity and the algebraic matrix coefficient test with its central-character conclusion. The geometric identification of holonomy and the compact-group spectral decomposition are proved in the paper.

The main declaration is \`TwistedSign.centralSelection\`. This distribution includes 12 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Read and Saleur compute the SU(n) examples. Their Theorem 1 concerns the anomaly and its indicator. The issue here is the action of the center on the quantization line for every compact group in their class. A search for this prediction, competing constructions and later versions found no earlier general answer. The ingredients of the proof include standard line-bundle and compact-group theory.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
