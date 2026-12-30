# Lauren Williams (Harvard), with D. Kim

| Question | Answer |
|---|---|
| arXiv 2106.13378, Problem 11.3: are the steady state weights of the inhomogeneous TASEP positive sums of double Schubert polynomials times jump rates, and is there a variety behind them? | Yes, with an explicit variety for each state |
| Problem 11.2: a combinatorial proof of the monomial factor theorem | Given, with multiline queues |

Manuscript: [tasep_double_schubert.pdf](tasep_double_schubert.pdf) (LaTeX in `source/`).

## Checked in Lean

Lean checks `monomial_factor`: the combinatorial statement for 11.2, for all n. `double_schubert_positivity`: 11.3 for Defant's formula, with standard facts from geometry as stated hypotheses. `stationary`: the case n = 4 without hypotheses. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

`sh run_checks.sh` takes less than a minute.

## Limits

11.3 starts from a formula of Defant (arXiv 2612.35056, December 2026).

Not refereed. Results, proofs, programs and text were produced by AI systems.
