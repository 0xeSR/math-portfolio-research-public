# A boundary obstruction for signed cells of symmetric matrices

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H001.pdf) · [LaTeX source](H001-TeX.zip) · [Lean project](Harvard001.zip)

**Published principal formal edition:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25789177) · [PDF](Principal_Lean_Edition/H001.pdf) · [LaTeX](Principal_Lean_Edition/H001.tex) · [Lean sources and replay](Principal_Lean_Edition/H001-Lean-Source-and-Verification.zip). Seven standard-axiom declarations, fresh trust-zero Lean 4.34.1 and independent kernel replay PASS. Exact continuous-orthant image obstruction for the entire strict alternating principal-minor sign locus; excludes entrywise-positive variant and contained-chart construction; cluster interpretation is prose.

## Question

Can a cluster structure on symmetric matrices have the strict alternating principal-minor sign locus as one signed cell?

Lauren K. Williams and Alan Yan, [Signed seeds and G-gradings on cluster algebras](https://arxiv.org/pdf/2610.03612v1#page=21), Question 6.10, page 21, version 1.

## Answer

No for every size at least two. Even the part with entrywise positive matrices cannot be the image of one seed orthant. The paper also gives an explicit construction for the weaker requirement of containment in the sign region.

## Scope of verification

Lean proves that for every index set with two distinct indices, the real symmetric locus defined by the required inequalities for every nonempty principal submatrix cannot be the range of a continuous map from a positive orthant. The paper applies Williams and Yan’s Theorem 4.13. The expanded argument for entrywise positive matrices is a separate proof in prose. Lean also verifies the bounded monomial step.

The main declaration is \`PrincipalSigns.noSeedOrthant\`. This distribution includes 7 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The original paper states Question 6.10 after ruling out the authors’ particular cluster structure. Boege, Selover and Zubkov study the topology of principal-minor sign patterns, including disconnected realization spaces (https://arxiv.org/abs/2407.17826). I found no answer to Question 6.10 or to the positive-entry variant in searches by title, identifier, authors, principal-minor signs, cluster charts and Lorentzian matrices.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
