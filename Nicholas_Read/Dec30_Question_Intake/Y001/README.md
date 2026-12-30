# A local ladder with a transition in generalized R\'enyi negativity

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](Y001.pdf) · [LaTeX source](Y001-TeX.zip) · [Lean project](Yale001.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791408) · [PDF](Published_Scoped_Edition/Y001.pdf) · [LaTeX](Published_Scoped_Edition/Y001.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/Y001-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Can a different physical system exhibit the transition from volume to logarithmic scaling across index two for generalized Rényi negativity?

Yahui Li, Frank Pollmann, Nicholas Read and Pablo Sala, [Highly entangled stationary states from strong symmetries](https://arxiv.org/pdf/2406.08567v3#page=17), Section VII, page 17, version 3, and equations (15) and (59).

## Answer

Yes. The normalized ground projector of a finite-range spin ladder is a stationary mixed state with generalized negativity L log 2 + O(1) for fixed 0 < n < 2 and log(L+1) + O(1) for fixed n > 2. The bipartition separates the legs. The construction is an existence theorem and does not assume unique preparation by a local channel.

## Scope of verification

Lean checks the full flagged density matrix, positivity of its real quadratic form, unit trace, the projector identity, the partial transpose, its squared singular values, the real-index moment formula and uniform finite-size bounds on both sides of two. The spectral interpretation, realization by local projectors and the crossover limit are proved in the manuscript.

The main declaration is \`WallNegativity.transition\`. This distribution includes 21 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Li, Pollmann, Read and Sala gave the Temperley–Lieb example, a general sector formula and an explicit question about other systems. The construction here uses an ordered binary string and a free string. The paper on entanglement cost hierarchies (https://arxiv.org/abs/2506.04637) concerns a separation of measures in fragmented states. I found no earlier answer establishing this index transition for another stationary system in the searches recorded here.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
