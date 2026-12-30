# Real roots and critical points of randomly permuted polynomials

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V007.pdf) · [LaTeX source](V007-TeX.zip) · [Lean project](Vu007.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791345) · [PDF](Published_Scoped_Edition/V007.pdf) · [LaTeX](Published_Scoped_Edition/V007.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V007-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

What is the leading asymptotic for the expected number of real roots of the polynomial whose coefficients are a uniform permutation of the first n positive integers, and of its fixed derivatives?

Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran and Van H. Vu, [The anti-concentration phenomenon with respect to random permutations](https://arxiv.org/pdf/2512.21779v2#page=52), Section 12.1, last bullet on p. 52, the explicit case wᵢ = i and its fixed derivatives. See the polynomial convention on p. 12..

## Answer

For derivative order d the leading term is (1+√(2d+1)) log n / (2π). The undifferentiated polynomial has leading term (log n)/π. The normalized count converges in every finite positive moment. A more general theorem allows bounded standardized lists, repeated values, zeros and changing mean. It does not classify all unbounded arrays.

## Scope of verification

Four Lean modules prove a finite projection spacing estimate, a disk-factor loss and rare-count moment inequality, the real trigonometric limits yielding the constants, and mean-square convergence from the stated separated-scale correlation bounds. The analytic and probabilistic proofs supplying those bounds, including the functional Gaussian convergence, are in the manuscript. Exact Sturm checks supplement the proof.

The main declaration is \`ScaleAverage.meanSquareLimit\`. This distribution includes 30 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The source explicitly identifies the expected count for weights i as unknown. Söze proves a logarithmic upper bound for nonzero roots of exchangeable polynomials. Do and coauthors prove an upper bound under a moment condition for derivatives. Results for independent coefficients give useful comparators. Searches by explicit case, sampling model, derivative questions and preprint number did not locate this leading asymptotic for permutations.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
