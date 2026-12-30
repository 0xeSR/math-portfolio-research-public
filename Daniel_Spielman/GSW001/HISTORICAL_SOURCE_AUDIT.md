# Independent source audit (canonical manuscript revision)

The original archive checksum inventory was verified before any edits; SUPPLIED-SHA256SUMS.txt retains that inventory, so its original PDF/TeX and README entries intentionally differ after the canonical revision. All Lean files remain byte-identical. SHA256SUMS is the current inventory.

The pinned local compiler is Lean 4.29.0-rc4, exact commit 95583d74bd14ff8cc2b789347d15dfdad1259f97, and the source checkout commits to Mathlib 294b7c26a7cac74c34b43ddace82c85ebff331b1. The fresh trust-zero invocation fails at its first external imported module because the compiled dependency closure is unavailable locally, not due to a demonstrated theorem error. The receipt is fresh-attempt.log. No fresh independent kernel pass is available.

## GSW001 — historical single question, negative resolution in writing

Primary sources independently checked: Harshaw–Sävje–Spielman–Zhang arXiv:1911.03071v5 §8 (PDF page 36) expressly asks for the actual covariance substitution; Harshaw dissertation (2021), §2.8, printed page 48, explicitly asks for the corresponding true-variance HT tail. Theorem 2.20 there uses ≥ and all γ>0, so the exact threshold-2 counterexample matches. These are one question family, not two ordinals.

Independent algebra: the minimizer of the augmented squared objective with pivot=1 is u_other=−(1−φ); both maximal steps ±1, then the other terminal sign agrees with the pivot with probability φ/2. Thus discrepancy S has masses φ/4 at ±2 and remainder at zero, exact E S=0 and Var S=2φ. The test projection mS gives exponential moment at least m/6 with φ=m^-3, m=24(C+1), whereas the proposed RHS is at most exp(1). For HT, potential outcomes all one imply error S, so probability at threshold two is φ/2; φ=m^-2, m=4(C+1) gives exp(1/(Cφ))>4m². Both proofs establish strict counterexamples simultaneously for every universal C>0. Fixed-φ instance-dependent bounds are not excluded.

Principal actual finite-law Lean declarations: SpielmanGSW.literal_covariance_matrix_counterexample and SpielmanGSW.ht_true_variance_tail_counterexample. Supplied kernel.log and independent-kernel.log are byte-identical (not separate independently auditable kernel receipts); treat both as one archival build record. Missing Mathlib.Analysis.Complex.Exponential, ExponentialBounds, SpecialFunctions.Log.Basic and Mathlib.Tactic. Exact rational enumeration reran successfully. No priority guarantee; targeted searches found the original question and deterministic proxy bounds, no prior exact counterexample.
