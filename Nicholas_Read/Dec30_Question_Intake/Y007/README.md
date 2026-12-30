# Counting clustered quantum Hall wavefunctions on a torus

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y007.pdf) · [LaTeX source](Y007-TeX.zip) · [Lean project](Yale007.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791505) · [PDF](Published_Scoped_Edition/Y007.pdf) · [LaTeX](Published_Scoped_Edition/Y007.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y007-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Can the cyclic zero-energy count for clustered quantum Hall states be derived directly from wavefunctions on the torus, for arbitrary clustering level and particle number?

Nicholas Read, [Wavefunctions and counting formulas for quasiholes of clustered quantum Hall states on a sphere](https://arxiv.org/pdf/cond-mat/0601678v2#page=7), Final paragraph before the acknowledgments on p. 7, together with the periodic exclusion rule on pp. 6–7.

## Answer

The proposed derivation identifies the dimension on every smooth complex elliptic curve with the number of indexed cyclic occupations obeying the adjacent-pair bound. It includes the odd-flux saturated case, a center-of-mass factor for extra pair zeros, the fermionic count and a correction for overcounting when using endpoint upper bounds.

## Scope of verification

Lean checks polarized determinant vanishing at a triple coincidence, the cyclic palette decomposition and gap rules, the endpoint correction, and the numerical identities in the cover and dimension arguments. The algebraic geometry, degeneration and assembly are in the manuscript. Independent exact checks include kernels on three smooth cubics.

The main declaration is \`RankTwoCluster.threeCoincident\`. This distribution includes 19 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Read asks for a derivation from the wavefunctions. Ardonne and coauthors study the thin-torus and fusion counts. Repellin and coauthors test a different symmetrization numerically. Searches on quasihole counting, elliptic curves, symbolic powers and secant varieties did not reveal an earlier proof of the full wavefunction count at arbitrary flux and clustering level. The one-dimensional exclusion rule and the expected degeneracies predate this work.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
