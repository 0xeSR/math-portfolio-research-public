# Singularity of matrices with independently permuted rows

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V009.pdf) · [LaTeX source](V009-TeX.zip) · [Lean project](Vu009.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791384) · [PDF](Published_Scoped_Edition/V009.pdf) · [LaTeX](Published_Scoped_Edition/V009.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V009-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For independent uniform permutations of one real list with nonzero sum as the rows of a square matrix, can the singularity estimate be made exponential? Can the largest multiplicity approach the full length within a polynomial gap?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=13), Section 3.3, immediately after Theorem 3.9 on p. 13. Both the exponential and sparse multiplicity refinements are treated in one paper..

## Answer

Writing d for the number of entries outside a most frequent value, the proposed bound is exp(−c d) for d ≥ C log n. In particular it covers a linear gap and every fixed positive power gap. At d = log n + s with s converging to a constant the singularity probability tends to 1 − exp(−exp(−s)). No perturbed or superexponential estimate is claimed.

## Scope of verification

Lean checks the real-line sublevel-set volume growth for sine phases, the basis extension and summation used in the exchange, the coordinate bound, and several sparse-column and probability inequalities. The finite characteristic-function comparison, conditioning, combinatorial probability estimates and limiting arguments are completed in the manuscript. Supplementary enumeration uses exact arithmetic.

The main declaration is \`PhasePacking.shifts\`. This distribution includes 14 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The question appears following the general real-vector theorem in the original paper. Tran proves an exponential bound for a balanced binary row. Ferber, Kwan and Sauermann give a threshold result for binary rows. Searches on random permutations of real lists, the source identifier and subsequent papers found no earlier general exponential bound or general critical-window formula. The comparison with a sparse row draws on established singularity methods.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
