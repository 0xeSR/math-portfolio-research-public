# ST-DIA-02: independent omission intake audit

## Source
2003 §5 Problem 8 main GSR case, p.19 https://yaroslavvb.com/papers/diaconis-mathematical.pdf#page=19 ; exact modern open strategy target Krityakierne–Thanatipanonda 2023 §3 https://arxiv.org/abs/2107.11142 . Same numbered problem as ST-DIA-01 but distinct posed model. Their earlier refutation of McGrath and posterior criterion are prior and not counted as original. Their FastBG enumerates permutations; nonenumerative exact prefix formula is contribution.

Official archived technical report dated August 2002, final publication 2003: https://statistics.stanford.edu/technical-reports/mathematical-developments-analysis-riffle-shuffling . Stanford repository direct access was unavailable, but indexed source pages 18 and 19 exposed the literal numbered questions. Original prior-audit documents retained. Distinct from ST-DIA-04 (1997 quartic separation) and ST-DIA-05 (2013 added generator). Do not count shared modules, variants, or examples as repeated original results.

## Mathematical review
Re-derived inverse-descent bookkeeping, normalized Eulerian deletion recurrence, actual complete suffix count, exact conditional prefix sums and greedy global optimality; bit cost polynomial in n,k. Classical Bayer–Diaconis physical law cited and specified as model, not separately mechanized; probability normalization, private randomness and runtime in writing. Complete written general strategy and actual weighted principal formal proof under known exact distribution. No claim of new McGrath disproof, unconditional score computation, or absolute priority.

## Supplied verification and integrity
Diaconis.Riffle.riffle_optimal (n k : ℕ) (p : Diaconis.Policy) : value n (2^k) p [] (List.range n) ≤ value n (2^k) (greedy n (2^k)) [] (List.range n). Principal file Riffle/Optimal.lean SHA 1852efa44cee121e711af19a28b12b2a0d2e59d3c13568d95c95d41a798078d2. Eleven modules (six exact dependencies shared with ST-DIA-01, five new); historical root receipt BUILD lines and standard axioms, independent audit reports all five new modules after earlier dependencies. All packet hashes match original ZIP entries.

Original nested attachment SHA256: d17a8afff7eac96472bdab1294f192277e817145517b29ccd3a9caefb39123c6. Every internal SHA256SUMS entry passed. Original nested ZIP contents match all extracted master entries, including receipt and manifest. No source admits, sorry, custom axioms, or native_decide detected; printed axiom sets restricted to propext, Classical.choice, Quot.sound.

Fresh independent numerical checks included in finite-check.log, illustrative only. Original source Lean 4.19.0 / Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b; replay script retains original exact pin. No fresh Lean replay in current environment, no independent kernel pass newly claimed. Current strict gate requiring a fresh principal replay remains held. Historical complete principal source and supplied trust-zero receipts are present. This archive is a private catalog-ready preservation edition, not a published record.
