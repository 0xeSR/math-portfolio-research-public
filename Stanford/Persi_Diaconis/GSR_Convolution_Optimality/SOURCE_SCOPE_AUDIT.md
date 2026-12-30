# ST-DIA-03: independent omission intake audit

## Source
2003 §5 Problem 6 main GSR repeated-convolution optimality, p.18 https://yaroslavvb.com/papers/diaconis-mathematical.pdf#page=18 . Exact indexed text confirms conditionally uniform interleaving premise and question closest to uniform under two and general k convolutions. Auxiliary cyclic-group minimizer is separate and not solved.

Official archived technical report dated August 2002, final publication 2003: https://statistics.stanford.edu/technical-reports/mathematical-developments-analysis-riffle-shuffling . Stanford repository direct access was unavailable, but indexed source pages 18 and 19 exposed the literal numbered questions. Original prior-audit documents retained. Distinct from ST-DIA-04 (1997 quartic separation) and ST-DIA-05 (2013 added generator). Do not count shared modules, variants, or examples as repeated original results.

## Mathematical review
Re-derived all actual cuts and resulting laws, pairwise orthogonal idempotents, arbitrary-k convolution formulas, TV inequality, sorted majorization and entropy implication. Verified same-binomial-cut biased interleaving and legal perfect law witness. Prior V. I. Sherstnev square-root family (doi 10.1137/S0040585X97979937; Russian source p.598, English pp.550–555), prior Diaconis–Shahshahani uniform square roots, explicit credit. The perfect law is not counted separately or asserted novel. Complete written and principal formal negative answer to GSR optimality; entropy implication in writing, no cyclic optimization or absolute priority assertion.

## Supplied verification and integrity
Diaconis.Convolution.Q_strictly_better (k : ℕ) : tv (repeatLaw Q (k+1)) < tv (repeatLaw G (k+1)); prefix_majorization all k and j : Fin 7; perfect_twice states conv perfect perfect=uniform. Principal standalone ThreeCard.lean SHA e0b2f9e48d2ed5752ae260e375800983da31da0a42f168c62e675e155cecc3cf. Historical replay log has all nine endpoint axiom reports and reference checks; independent isolated trust-zero replay audit explicitly ties source SHA. All source hashes and original ZIP byte contents match.

Original nested attachment SHA256: d5ae6b9c98793f0ec05c8ae5ce9df2bf8384438d3a848e81d932e3afba563c77. Every internal SHA256SUMS entry passed. Original nested ZIP contents match all extracted master entries, including receipt and manifest. No source admits, sorry, custom axioms, or native_decide detected; printed axiom sets restricted to propext, Classical.choice, Quot.sound.

Fresh independent numerical checks included in finite-check.log, illustrative only. Original source Lean 4.19.0 / Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b; replay script retains original exact pin. No fresh Lean replay in current environment, no independent kernel pass newly claimed. Current strict gate requiring a fresh principal replay remains held. Historical complete principal source and supplied trust-zero receipts are present. This archive is a private catalog-ready preservation edition, not a published record.
