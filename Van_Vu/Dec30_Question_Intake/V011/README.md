# A minimum-degree obstruction to random symmetric sparsification

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V011.pdf) · [LaTeX source](V011-TeX.zip) · [Lean project](Vu011.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791399) · [PDF](Published_Scoped_Edition/V011.pdf) · [LaTeX](Published_Scoped_Edition/V011.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V011-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

If a symmetric matrix has at least m nonzeros per row, does retaining each symmetric pair with probability p above (1+ε) log(n)/m and below 1/2 give a nonsingular matrix with high probability?

Kevin P. Costello and Van Vu, [On the Rank of Random Sparse Matrices](https://arxiv.org/pdf/0711.2696v1#page=23), Section 10, Conjecture 10.3 on p. 23. The sparsification model is defined on p. 1..

## Answer

No. Nonsingular zero-diagonal examples with row degrees asymptotic to n/2 and strong neighborhood expansion lose order √n in rank even at a polynomial factor above the proposed threshold. A separate unweighted construction has the same rank obstruction.

## Scope of verification

Lean proves the determinant support obstruction, bounds the number of available endpoints, verifies the trivial kernel equations for the original weighted matrix and proves the probability estimate from the expected matching size. The asymptotics and zero-one variant are in the manuscript.

The main declaration is \`MaskedMatching.necessary\`. This distribution includes 7 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The source proposes a criterion involving only the minimum row count. The elementary unbalanced bipartite obstruction alone would allow a singular input. The example here instead starts from an invertible matrix with strong expansion. Searches for the conjecture by number and for related deterministic support criteria found no earlier resolution of this question.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
