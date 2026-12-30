# Sign variation does not characterize the amplituhedron

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H010.pdf) · [LaTeX source](H010-TeX.zip) · [Lean project](Harvard010.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791313) · [PDF](Published_Scoped_Edition/H010.pdf) · [LaTeX](Published_Scoped_Edition/H010.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H010-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For a totally positive (k+m)-plane W, is every m-plane X inside W whose nonzero vectors have between k and k+m−1 sign changes of the form V⊥ ∩ W for a totally nonnegative k-plane V?

Steven N. Karp and Lauren K. Williams, [The m=1 amplituhedron and cyclic hyperplane arrangements](https://arxiv.org/pdf/1608.08288v2#page=14), Problem 3.17, following Lemma 3.16 on p. 14. The separate extension problem 3.14 has an earlier counterexample..

## Answer

No. At (n,k,m)=(8,2,5) a three-row integer certificate supplies every separator but rules out a totally nonnegative two-plane. The construction extends to all k ≥ 2, m ≥ 5, n ≥ k+m+1. At n=k+m+1 it works for every positive W.

## Scope of verification

Lean checks the strict sign separators and variation exclusions, the pivot recovery of every annihilating row, the cross-product dependency, the nonexistence of a nonnegative rank-two pair, and the scalar estimates for extensions. The Grassmannian interpretation and dimension extensions are in the paper. The exact rational supplement tests larger cases.

The main declaration is \`NoPositivePair.noPlane\`. This distribution includes 23 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

Karp and Williams explicitly distinguish Galashin's earlier obstruction to extension in Problem 3.14 from their remaining Question 3.17. Searches by problem number, intrinsic sign description, variation, crossing, winding, and odd and even values of m found no prior counterexample to this test. The example concerns all test vectors and the closed B-amplituhedron. It is independent of the ledger's questions on signs of polynomial inequalities for individual tiles.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
