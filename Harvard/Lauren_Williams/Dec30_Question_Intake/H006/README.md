# A single-height formula for staircase tableaux of prescribed type

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H006.pdf) · [LaTeX source](H006-TeX.zip) · [Lean project](Harvard006.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791286) · [PDF](Published_Scoped_Edition/H006.pdf) · [LaTeX](Published_Scoped_Edition/H006.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H006-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Find an explicit formula for the weight polynomial of staircase tableaux of any specified diagonal type, with all four boundary weights and q free.

Sylvie Corteel, Richard Stanley, Dennis Stanton and Lauren Williams, [Formulae for Askey–Wilson moments and enumeration of staircase tableaux](https://arxiv.org/pdf/1007.5174v2#page=26), Problem 5.2 on p. 26.

## Answer

The polynomial is a finite sum over bounded height sequences. Each step has an explicit binomial weight. Prepaying the q factors to the left of each delta removes the second row counter and makes the formula subtraction-free. Evaluation works even at zero parameters.

## Scope of verification

Lean proves the power-series kernel formula for the column recurrence, the delta prepayment identity and agreement of the bounded sums at arbitrary word lengths over every commutative semiring. The manuscript gives the direct bijection with legal fillings and relates the recurrence to published transfer matrices. A separate cell enumeration checks every coefficient through size five.

The main declaration is \`ColumnKernel.closedFormula\`. This distribution includes 9 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The earlier two-counter transfer matrices have recursively defined entries. Laborde-Zubieta gives positive recurrences on words. The question asks for an explicit formula. I looked for closed formulas for a prescribed type in the four boundary variables, including subsequent ASEP work. I found no prior such solution. The contribution is the finite binomial formula. Positivity already follows from the tableau definition.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
