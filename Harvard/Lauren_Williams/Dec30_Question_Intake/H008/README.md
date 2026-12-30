# Vanishing positroid intersection without a deficient plabic subgraph

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](H008.pdf) · [LaTeX source](H008-TeX.zip) · [Lean project](Harvard008.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791307) · [PDF](Published_Scoped_Edition/H008.pdf) · [LaTeX](Published_Scoped_Edition/H008.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/H008-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

For a positroid variety of dimension km, is vanishing of the m-intersection number equivalent both to containment of a lower-rank family and to the existence of the proposed subgraph after plabic moves?

Chaim Even-Zohar, Matteo Parisi, Melissa Sherman-Bennett, Ran Tessler and Lauren Williams, [Plabic Tangles and Cluster Promotion Maps](https://arxiv.org/pdf/2508.02891v2#page=29), Conjecture 6.6 on p. 29, with the orientation and deletion conditions of Proposition 6.5 on pp. 28–29.

## Answer

No. At k = m = 4 on twelve boundary points the intersection number is zero and the rank-three containment condition holds. Every coordinate contraction has dimension at least the required threshold, so no permitted subgraph can be a witness. Direct sums extend the counterexample to all k ≥ 4 at m = 4.

## Scope of verification

Lean verifies the complete minor, support, bounded affine permutation and contraction computation on the two matrices, and the row projection and parameter recovery identities over a field. A second program independently computes the ranks of the projected chart differentials. The Grassmannian incidence and the implication from subgraph deletion are established in the manuscript.

The main declaration is \`NecklaceTest.noSmallContraction\`. This distribution includes 20 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The source proves sufficiency of the graph certificate and proves the equivalence for trees. I searched for a solution to Conjecture 6.6, including subsequent work on promotions and the public problem record. No earlier counterexample or general resolution was found. The zero-intersection criterion differs from the positivity questions in the same article.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
