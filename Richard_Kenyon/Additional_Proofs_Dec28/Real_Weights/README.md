# Richard Kenyon (Yale)

| Question | Answer |
|---|---|
| arXiv 2401.01876, Section 3: are the complex edge weights with real dimer probabilities always real? | No, not even for planar graphs |

Manuscript: [planar_dimer_nonreal.pdf](planar_dimer_nonreal.pdf) (LaTeX in `source/`).

## Checked in Lean

Lean checks the example: same edge probabilities, not gauge equivalent to real weights (`main`). That the graph is planar is seen in the figure. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

`check.py` is an independent exact check.

Not refereed. Results, proofs, programs and text were produced by AI systems.
