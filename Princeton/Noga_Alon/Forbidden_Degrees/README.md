# A monotone polynomial-time algorithm for Alon’s forbidden-degree problem

Complete deterministic polynomial-time solution to Alon 2016 Combinatorial Nullstellensatz slide 11 graph corollary / 2022 UCI question: perfectly matchable bipartite graph, arbitrary prescribed integer forbidden degree at each right vertex; choose left subset avoiding each degree. At most n threshold additions, O(n+|E|) postmatching queue. Actual bounded algorithm and correctness proved with supplied matching, exact Lean 4.19 source and two matching trust-zero receipts, four standard-only axiom reports per run; no fresh compiler replay. Executable test suite independently rerun, 28196 passes. Complexity and standard initial matching finder written; not arbitrary-field permanent lemma.

[Manuscript](PR-ALON-07.pdf) · [LaTeX](PR-ALON-07.tex) · [Lean source and verification](PR-ALON-07-Lean-Source-and-Verification.zip). Original anonymous supplied packet archived privately.

**Published preprint:** [DOI 10.5281/zenodo.25751210](https://doi.org/10.5281/zenodo.25751210) (v1, December 29, 2026); concept DOI [10.5281/zenodo.25751209](https://doi.org/10.5281/zenodo.25751209). All three public file MD5 checksums match the local canonical PDF, LaTeX source and Lean verification package.
