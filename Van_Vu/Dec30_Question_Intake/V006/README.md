# Small windows for joint permutation sums along general score curves

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V006.pdf) · [LaTeX source](V006-TeX.zip) · [Lean project](Vu006.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791346) · [PDF](Published_Scoped_Edition/V006.pdf) · [LaTeX](Published_Scoped_Edition/V006.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V006-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Do the joint bounds for permutation sums extend to polynomial degrees with gaps? Can the estimates in Theorems 2.6, 2.8, 6.4 and 2.9 be extended beyond polynomial scores?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=52), Theorem 2.10 follow-up on p. 9 and the nonpolynomial extension question in Section 12.1 on p. 52, counted jointly.

## Answer

Yes. Positive-density spacing in each projection suffices in any fixed dimension. It holds for the stated polynomial families of arbitrary distinct positive degrees and for fixed analytic score curves with no affine relation. Both fine scales retain Gaussian decay at the exact radius with bounded scores. The two fine-scale statements need no bound on the largest weight difference.

## Scope of verification

Lean checks the projection estimate for all finite lists with the specified spacing, including the integer and fiber counts, the quadratic loss, saturation on weight pairs, the square mass identity and the finite two-block product estimate. The Fourier and probability arguments and the curve applications are in the paper.

The main declaration is \`ProjectedGaps.projection\`. This distribution includes 11 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The paper asks about degrees with gaps and extensions beyond polynomials. It notes related work intended elsewhere. I checked for subsequent preprints, including by the same authors, and did not locate these conclusions. Berger and coauthors study one-dimensional permutation concentration. The characteristic function bound is due to Roos.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
