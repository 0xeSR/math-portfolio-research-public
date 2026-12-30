# An exact algorithm for maximal visibility cliques of parallel regular polygons

**ST-VON-03 · Complete resolution · Jan Vondrák, Stanford University**

[Manuscript (PDF)](exact-visibility-algorithm.pdf) · [Lean source and reference implementation](Vondrak_C3_Lean_and_Source.zip) · [Original problem, Conjecture 3, p. 337](https://theory.stanford.edu/~jvondrak/data/visrep.pdf) · [Verification audit](Verification_Audit.md)

The manuscript provides a terminating exact algorithm for the maximum visibility clique of congruent aligned regular polygons whose pair intersections retain all sides. It works for all k≥3, hence includes every even k≥4 requested by the conjecture. The algorithm uses finite enumeration, strict Fourier–Motzkin elimination and exact algebraic coefficient arithmetic. This is a complete algorithm-existence answer, not a computed numerical maximum or a claim of efficient running time.

**Lean verification: Yes.** The supplied nine modules contain the main exact real geometry and maximum endpoint `VondrakFeasible.conjecture3_geometric_search`, field-parametric correctness `regular_polygon_maximum`, field transfer `maximum_over_extension` and terminating finite-search result. Trust-zero and independent endpoint receipts report standard axioms only. Their hashes were verified and the separate reference diagnostic reran successfully. The original pinned toolchain was not rerun at intake. The standard algebraic-number arithmetic implementation and external SymPy library are not themselves machine verified.

**Zenodo:** Zenodo: [10.5281/zenodo.25792724](https://doi.org/10.5281/zenodo.25792724).
