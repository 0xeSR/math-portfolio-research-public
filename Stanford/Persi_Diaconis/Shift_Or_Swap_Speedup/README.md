# An explicit third generator speeding up the forward shift-or-swap shuffle

**ST-DIA-05 · Persi Diaconis · Stanford University**

[Manuscript](ST-DIA-05.pdf) · [TeX source](ST-DIA-05.tex) · [Lean source and verification](Lean_Source_and_Verification.zip) · [Independent source and scope audit](SOURCE_SCOPE_AUDIT.md)

Complete written affirmative answer to the concrete odd-order adjacent-transposition/full-cycle example in Question 3 of Diaconis, *Some things we've learned (about Markov chain Monte Carlo)* (Bernoulli, 2013, p. 9): explicit third generator, forward law, uniformly over starting permutations, O(n²(log n)³) total-variation mixing bound, eventual o(n³). Not the broader optimal-added-element question or cutoff. Principal actual finite forward mixing and asymptotic endpoint: all 21 modules passed fresh pinned strict Lean 4.29 replay and both principal modules passed independent kernel verification. Exact principal theorem source unchanged; original historical sources and receipts retained. Prior work explicitly credited; historical priority not asserted.

Published preprint: [10.5281/zenodo.25746443](https://doi.org/10.5281/zenodo.25746443). Distinct from ST-DIA-01–04.
