# Paul Seymour (Princeton)

| Question | Answer |
|---|---|
| Barbados list 2018, Problem 6(e): if a graph is a union of two perfect graphs, is it an edge-disjoint union of a bounded number of perfect graphs? (This also answers 6(a), by Sivaraman.) | No |

Manuscript: [perfect_edge_partitions.pdf](perfect_edge_partitions.pdf) (LaTeX in `source/`).

## Checked in Lean

Lean checks the whole theorem (`answer_is_no`), with the version of Ramsey's theorem that it needs. The known fact that comparability graphs are perfect is quoted, not proved. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

A check of small cases.

Not refereed. Results, proofs, programs and text were produced by AI systems.
