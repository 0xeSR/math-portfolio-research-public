# A six-point obstruction to two triangle-visibility conjectures

**ST-VON-01 / ST-VON-02 · Complete resolutions · Jan Vondrák, Stanford University**

[Manuscript (PDF)](six-point-visibility-obstruction.pdf) · [Lean source and verification](Vondrak_C4_C5_Lean_and_Source.zip) · [Primary original paper, Conjectures 4 and 5](https://theory.stanford.edu/~jvondrak/data/visrep.pdf) · [Intake audit](Verification_Audit.md)

An explicit six-label rank array satisfies the original three combinatorial conditions, but no three planar affine projection coordinates can realize the orders. This rules out the equilateral triangle translates even without a visibility requirement, so it refutes both conjectures in the original paper.

**Full principal Lean proof:** Yes. The actual real-coordinate counterexample endpoints `VondrakVisibility.conjecture4_false`, `VondrakVisibility.conjecture5_false_stronger`, and the stronger `VondrakVisibility.no_arbitrary_projections` use only standard axioms in the supplied Lean 4.19 trust-zero and independent replay receipts. Both source-module hashes match the logs and the separate finite diagnostic was rerun at intake. The original pinned Lean/Mathlib build was not rerun here.

One manuscript resolves two explicitly distinct conjectures. It does not establish the exact maximum visibility clique size f(3), other questions in the paper, or a complete career portfolio.

**Zenodo:** Zenodo: [10.5281/zenodo.25792727](https://doi.org/10.5281/zenodo.25792727).
