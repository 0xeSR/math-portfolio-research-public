# When one overlap separates spin states

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y003.pdf) · [LaTeX source](Y003-TeX.zip) · [Lean project](Yale003.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791413) · [PDF](Published_Scoped_Edition/Y003.pdf) · [LaTeX](Published_Scoped_Edition/Y003.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y003-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

In the translation-invariant setting, does zero pseudodistance for just one fixed class of translated spin products imply equality of the states almost surely?

Nicholas Read, [Structural analysis of Gibbs states and metastates in short-range classical spin glasses: indecomposable metastates, dynamically-frozen states, and metasymmetry](https://arxiv.org/pdf/2406.13071v2#page=14), Equation (2.30) and the question before Lemma 1, pp. 13–14, with the symmetry convention on p. 16, version 2.

## Answer

No in general, even for a nearest-neighbor probe in a finite-range model after averaging global flips. For every nonempty finite probe one can construct a non-flip-symmetric counterexample as well. Under local perturbability of the nearest-neighbor couplings, a single even probe does separate typical flip-invariant extremal states in dimension at least two.

## Scope of verification

Lean checks the spin sign identities, zero and positive finite-window distances, block parity cancellation and the two-tilt algebra. The existence of the infinite-volume phases, metastate interpretation and positive result for locally perturbable disorder are in the paper.

The main declaration is \`SingleProbe.failure\`. This distribution includes 13 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Read’s Lemma 1 treats the joint family of probes. Standard incongruence work treats edge averages in specific spin glasses. These statements do not settle Read’s general question about one translate class. Searches by paper title, metastate, bond overlap, single pseudometric and local perturbations found no earlier complete answer to this formulation.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
