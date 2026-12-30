# ST-DIA-01: independent omission intake audit

## Source
2003 §5 Problem 8 easier top-to-random variant, PDF p.19. Exact source text indexed and cross-checked https://yaroslavvb.com/papers/diaconis-mathematical.pdf#page=19 . The guessing objective is sum of correct guesses under complete feedback after fixed known k. Distinct from main ordinary GSR variant ST-DIA-02 (same numbered question, different explicit variant).

Official archived technical report dated August 2002, final publication 2003: https://statistics.stanford.edu/technical-reports/mathematical-developments-analysis-riffle-shuffling . Stanford repository direct access was unavailable, but indexed source pages 18 and 19 exposed the literal numbered questions. Original prior-audit documents retained. Distinct from ST-DIA-04 (1997 quartic separation) and ST-DIA-05 (2013 added generator). Do not count shared modules, variants, or examples as repeated original results.

## Mathematical review
Re-derived physical predecessor formula and Stirling combinatorial law, exact compatibility count factorial ratio, weighted-score maximizer, and randomized extension and bit cost in writing. Classical distribution credited to Diaconis–Fill–Pitman 1992; prior no-feedback model distinct. Complete written answer, actual principal deterministic score inequality formalized. Randomized averaging, probability normalization and runtime are written, not mechanized. No matching earlier efficient strategy identified in supplied/targeted search; no priority assertion.

## Supplied verification and integrity
Diaconis.physical_optimal (n k : ℕ) (p : Policy) : directValue n k p [] (List.range n) ≤ directValue n k (greedy n k) [] (List.range n). Principal file FeedbackValue.lean SHA 70130005cb28d411ee5a02d6e2031cac465d1aa7326a68fe75e0710d2a98b481. Six source modules, six reported BUILD passes, independent replay audit states exact trust-zero successful isolated build, final endpoint standard axioms. All source files and prior original ZIP contents byte-match master entries.

Original nested attachment SHA256: 725b06a275818d3267fb6fa32e8d4b14079bf1ebe49fb903bf54121c2566245f. Every internal SHA256SUMS entry passed. Original nested ZIP contents match all extracted master entries, including receipt and manifest. No source admits, sorry, custom axioms, or native_decide detected; printed axiom sets restricted to propext, Classical.choice, Quot.sound.

Fresh independent numerical checks included in finite-check.log, illustrative only. Original source Lean 4.19.0 / Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b; replay script retains original exact pin. No fresh Lean replay in current environment, no independent kernel pass newly claimed. Current strict gate requiring a fresh principal replay remains held. Historical complete principal source and supplied trust-zero receipts are present. This archive is a private catalog-ready preservation edition, not a published record.
