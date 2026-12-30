# Noga Alon (Princeton), with Grabarz, Grytczuk and Wieclawska

| Question | Answer |
|---|---|
| arXiv 2612.09956, Conjecture 1.2: can every necklace with k colours and valued beads be split fairly (EF1) among t thieves with (t-1)(k+1) cuts? | No. It fails for three thieves and every k >= 2. For three thieves 2k+3 cuts always suffice, and this is best possible |

Manuscript: [three_thieves.pdf](three_thieves.pdf) (LaTeX in `source/`).

## Checked in Lean

Lean checks the conjecture with the definitions of the paper, and that it is false (`conjecture_false`). For the bound 2k+3 only the lemmas are in Lean, not the topological part. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

`verify_counterexample.py` checks the example by brute force in about a second.

## Limits

The exact number of cuts for four or more thieves is a further question and stays open.

Not refereed. Results, proofs, programs and text were produced by AI systems.
