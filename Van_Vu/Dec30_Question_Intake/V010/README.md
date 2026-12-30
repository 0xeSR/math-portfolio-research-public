# A sharp atom threshold for inhomogeneous symmetric random matrices

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V010.pdf) · [LaTeX source](V010-TeX.zip) · [Lean project](Vu010.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791390) · [PDF](Published_Scoped_Edition/V010.pdf) · [LaTeX](Published_Scoped_Edition/V010.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V010-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Does an off-diagonal atom bound of 1 − (1+ε) log(n)/n suffice for nonsingularity of an independent-entry symmetric matrix with high probability?

Kevin P. Costello and Van Vu, [On the Rank of Random Sparse Matrices](https://arxiv.org/pdf/0711.2696v1#page=23), Section 10, Conjecture 10.2 on p. 23. The manuscript treats both diagonal conventions..

## Answer

Yes for any fixed or independent diagonal. The proposed result gives the exact worst-case limiting singularity probability in the critical window and permits any deterministic graph of random positions of minimum degree above half by a fixed fraction. An unrestricted dependent diagonal makes the literal statement false.

## Scope of verification

Lean proves the common support bound for sparse linear images, the singleton obstruction, the spanning column selection, the nullity-drop and Schur steps, and the exposure, overlap and drift inequalities. The probability argument, simultaneous estimates and limit are given in the manuscript.

The main declaration is \`SparseImage.envelope\`. This distribution includes 22 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The source treats uniform sparsification and asks for general location of the largest atoms. Addario-Berry and Eslava give the hitting-time result for ordinary random graphs. Liang, Yu and Yu address fixed atom bounds. Jung, Lee and Yu study balanced p-adic cokernels. The critical-window worst case for complex entries with arbitrary deterministic shifts and dense deterministic supports was not found in searches by author, theorem, sparsity and support model.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
