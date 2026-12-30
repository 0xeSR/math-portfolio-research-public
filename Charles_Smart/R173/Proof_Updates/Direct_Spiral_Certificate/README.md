# Reproduction

The certificate is mathematical data, not a saved numerical solution assumed correct. `certificate.json` has the explicit integer knots, Hermite values and derivative values, rational parameters and exact rational mean described in the manuscript. The SHA-256 of that data is `af32eea010f4b4465df5a57952732e26754b7fc32d93221f8ea92bbbd4b9dab3`.

Run `bash replay.sh` in this directory. Requires only Python 3 standard library and Bash. The eight disjoint exact integer interval checks together cover every one of the 25,465 segments, using 448,655 accepted closed dyadic subcells at maximum depth 8. Each leaf verifies `N + D_*/2 < 0` with positive denominator `D_*`, so the actual angular linearized residual is less than `-1/2`. No floating-point arithmetic enters the certificate decisions. The script separately verifies the exact source signs at phases 0 and 0.97·2π. Receipts are in `Receipts/`. The preserved original executed interval checker SHA-256 was `dfc1e9dfee9d5bfa9555fbab25c3c57f1414f16e5282289340ded3b7bf3a82ce`; the portable `verify_exact.py` has the same interval core, a file-relative default input path and an added source-sign test (the latter separately replayed). The exact mean and endpoint continuity are checked automatically.

For an independently implemented check using the expanded Hessian formula, run `python3 verify_independent_binary64.py certificate.json` (NumPy required). The preserved run in `Receipts/independent_binary64.log` accepted 556,941 subcells with no residual-positive/unresolved cell. It tests strict negativity, not the stronger uniform margin of the integer verifier. Its default path alone was made relative to the script directory. Certificate proof does not rely on this binary64 check.

The computation was found by a numerical Riccati ODE search, but no numerical integration error bound is assumed by the proof. The real-analysis and nonlinear-perturbation proof in the manuscript translates the exact finite certificate to the continuum comparison counterexample. This is not a claim of full end-to-end Lean formalization.

The seven root-replayed Lean algebra modules are in the parent Proof_Updates directory.
