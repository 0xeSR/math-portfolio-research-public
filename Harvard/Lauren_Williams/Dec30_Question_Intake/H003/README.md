# A sharp cubic statistic for a fixed staircase type

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H003.pdf) · [LaTeX source](H003-TeX.zip) · [Lean project](Harvard003.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791283) · [PDF](Published_Scoped_Edition/H003.pdf) · [LaTeX](Published_Scoped_Edition/H003.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H003-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For a prescribed type, which signed-permutation statistic recovers the tableau’s q exponent?

Sylvie Corteel, Richard Stanley, Dennis Stanton and Lauren Williams, [Formulae for Askey–Wilson moments and enumeration of staircase tableaux](https://arxiv.org/pdf/1007.5174v2#page=26), Section 5, Problem 5.5, page 26, version 2.

## Answer

For each ordinary permutation, the signed statistic is a multilinear polynomial in its sign bits of degree at most three. Degree three is necessary already for four positions. The formula gives a signed-permutation answer for every type.

## Scope of verification

Lean checks the cycle threshold comparisons and local sign rules shared with H002. It also proves the cubic identity for every finite set of blanks under the local incidence rules, and certifies that the four-position example is not quadratic. The geometric correspondence with the original map and the moment corollary are in the text.

The main declaration is \`SignedCubic.fixedType\`. This distribution includes 13 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

This is the separately stated fixed-type question. It shares the zigzag correspondence with Problem 5.4, and adds a degree classification and sharp lower bound. Searches for fixed-type signed-permutation formulas and the original bijection did not reveal a previous solution. The insertion approach of Aval, Boussicault and Dasse-Hartaut answers a different question, Problem 5.8.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
