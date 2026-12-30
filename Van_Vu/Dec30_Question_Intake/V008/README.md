# An almost sure linear approximation for random hypergraph counts

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V008.pdf) · [LaTeX source](V008-TeX.zip) · [Lean project](Vu008.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791374) · [PDF](Published_Scoped_Edition/V008.pdf) · [LaTeX](Published_Scoped_Edition/V008.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V008-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Does the law of the iterated logarithm for counts of loose Hamilton cycles hold also for random 3-uniform hypergraphs with fixed edge probability?

Asaf Ferber, Daniel Montealegre and Van Vu, [Law of Iterated Logarithm for random graphs](https://arxiv.org/pdf/1607.08865v3#page=4), Theorem 1.8 and the explicit uniformity-three problem on p. 4, with the summability issue in (32) on p. 22.

## Answer

Yes, with both limsup and liminf in the common infinite hypergraph coupling. The count after standardization differs almost surely by o(1) from the standardized edge count. The proof applies to any fixed sequence of nonempty simple k-uniform patterns at fixed k ≥ 3 with maximum degree o(log n / log log n).

## Scope of verification

Lean verifies the tensorized fourth-moment estimate on binary product spaces, the overlap double sum, the exponent gains from component and degree bounds, and the almost sure transfer of both oscillation limits under summable tails. The pattern enumeration, its asymptotic estimates, the classical edge law and the application to random hypergraphs are given in the paper.

The main declaration is \`Fluctuations.inherited\`. This distribution includes 19 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The authors prove the central limit theorem at uniformity three and the iterated logarithm law from uniformity four on. Their second-moment estimate is not summable at three. Searches for that explicit remaining case and for a general spanning-pattern law did not locate a subsequent proof. The product-space moment argument uses standard hypercontractive ideas.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
