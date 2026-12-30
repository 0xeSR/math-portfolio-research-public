# Richard Schwartz (Brown)

| Question | Answer |
|---|---|
| arXiv 2111.08358, Conjecture 1.1 (Pentagram Rigidity): is a convex polygon with convex orbit always Poncelet? | No |

Manuscript: [pentagram_rigidity_counterexamples.pdf](pentagram_rigidity_counterexamples.pdf) (LaTeX in `source/`).

## Checked in Lean

Lean checks the conjecture for all coprime (n,k) is false (`conjecture_false`), by an explicit 10-gon. The general theorems of the paper are not in Lean. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

`verify.py` checks the 10-gon.

## Limits

The corrected conjecture proposed in the paper is open.

Not refereed. Results, proofs, programs and text were produced by AI systems.
