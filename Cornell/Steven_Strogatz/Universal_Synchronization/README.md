# Topic of Steven Strogatz (Cornell)

| Question | Answer |
|---|---|
| Which coupling law synchronizes every connected network? (Our own question, not one from a list) | On the circle: exactly the strictly concave ones. Such laws also work for rotations in space |

Manuscript: [universal_synchronization.pdf](universal_synchronization.pdf) (LaTeX in `source/`).

## Checked in Lean

Lean checks the classification on the circle and the theorem on rotations in space. The other groups and the theorems on manifolds are not in Lean. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

In `code/`; the last section of each manuscript says what they check.

Not refereed. Results, proofs, programs and text were produced by AI systems.
