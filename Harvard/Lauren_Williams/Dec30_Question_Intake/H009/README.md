# A positively oriented flag matroid with no realization over any field

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H009.pdf) · [LaTeX source](H009-TeX.zip) · [Lean project](Harvard009.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791311) · [PDF](Published_Scoped_Edition/H009.pdf) · [LaTeX](Published_Scoped_Edition/H009.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H009-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

If two positroids with their positive orientations form an oriented flag matroid, must there exist a simultaneous flag-positroid realization?

Jonathan Boretsky, Christopher Eur and Lauren Williams, [Polyhedral and Tropical Geometry of Flag Positroids](https://arxiv.org/pdf/2208.09131v5#page=5), Question 1.6 on p. 5. The single-exchange equations are specified in Definition 3.2 and orientation in Definitions 4.1–4.2..

## Answer

No. Two positroids of ranks 3 and 7 on ten elements satisfy every signed incidence test, yet no nested pair of linear spaces over any field has these supports. There is also a full-support finite weight vector satisfying all positive tropical single-exchange relations outside the ordinary tropical flag variety.

## Scope of verification

Lean checks both minor tables, all 2,025 mixed sign tests, the field-independent Plücker obstruction and nonexistence of an orthogonal pair. It also verifies the finite tropical mixed minima and their support. The paper explains complementary minors, the positive lifts and the tropical conclusion. An independent exact program checks the rank-seven dual and all three kinds of relations.

The main declaration is \`FlagObstruction.noPair\`. This distribution includes 11 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The authors establish the consecutive-rank theorem and ask for arbitrary pairs. Olarte identifies the same realizability question in the partial tropical setting. The 2026 flag-positroid pipe-dream paper concerns complete flags and elementary quotients. Searches by statement, authors, ranks, sign conditions and nonconsecutive flag Dressians found no previous resolution.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
