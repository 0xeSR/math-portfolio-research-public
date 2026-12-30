# Conjecture 9.5 — Gaussian integral spectrum

Research note for mathematical review, 25 December 2026.

**Result.** The printed conjecture in both the 2020 preprint and 2021 journal article is false. For every n ≥ 1, the probability of entirely Gaussian-integral spectrum for an iid fair-sign matrix is at least 2^(−floor(n²/2)). The construction actually has integer eigenvalues. For even orders, there is also an explicit nilpotent subfamily of size 2^((n²−n)/2).

- **Mathematical-note.pdf** is the concise complete mathematical argument.
- **proofs/Vu/** contains both formal proofs, including the unified all-n theorem on ordinary Fin n indices, all-order exact counts, characteristic polynomial factorizations, integrality of every root, and scaled probability lower bounds.
- **verification/** contains original and independent Lean check logs.
- **priority/** documents the literature reviewed, exact prior-work boundary, and caveats. Two independent searches found no prior explicit matching estimate or refutation; historical first discovery cannot be guaranteed. The simpler Kronecker-product observation is classical and credited as such. The optimal true exponent remains undetermined; only the stated conjecture is refuted.

## Reproduction

Install Elan/Lean using the included pin (Lean 4.19.0, Mathlib v4.19.0). From this directory:

    lake update
    lake exe cache get Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.Tactic
    lake build Vu

Then inspect the printed axiom reports, or run:

    lake env lean proofs/Vu/IntegralSpectrum.lean
    lake env lean proofs/Vu/IntegralSpectrumAllOrders.lean

The logs show only `propext`, `Classical.choice`, and `Quot.sound`. The results do not assume unpublished external theorems. No `sorry` or admitted declarations are used. The elementary interpretation of the finite probability ratio as contradicting the asymptotic is written in the mathematical note. No dependency cache or toolchain binary is distributed.
