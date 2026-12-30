# Rigorous phases of monitored quantum circuits — Version 6
December 24, 2026. Consolidated 96-page AI-assisted proof draft. All previous versions and the separate focused proof remain frozen, unchanged. External scientific review, historical priority and author assignment are pending.

## Main contents
Sections 1–24 preserve the mathematical body of Version 5, with a new front summary and contents. Sections 25–31 integrate the standalone ordinary finite-d Haar high phase strictly below bond percolation. Sections 32–41 supply the audited V6 refinements:
- full-rank stability below 1/2, uniform-input actual-output and same-record EB approximation, universal (not numerically evaluated) dimension-dependent high gap;
- high phase near locally dressed product/SWAP for any fixed informative efficient monitor, and the linear sufficient monitoring case;
- critical and strict-below-half mixed soft instrument distributions (distinct physical model);
- universal subcritical cluster moment, merged-face polynomial low phase with exponent d >= C(B+1) delta^-6, including independent general efficient good-purity links, and quantitative subcritical entropy/min-cut approximation;
- monotone normalized checkerboard resource crossing and multiport entropy upper cuts, strict reverse obstruction within the actual standard Haar high phase, and interval endpoint squeeze.

No unique p_c, actual entropy monotonicity, positive thermodynamic entropy density implying exponential passive time, historical priority, external peer review, or formal Lean certification is asserted. The proof uses actual Born outcomes through exact normalized reference likelihood.

## Reproducibility
- Monitored_Circuit_Phases_v6.pdf and .tex: the frozen consolidated manuscript.
- inherited_v5.tex and inherited_below_half.tex: unchanged prior source inputs (byte-matched against their original files).
- v6_*.tex: integrated V6 additions; assemble_v6.py checks all section/equation/theorem labels and bibliography before constructing the single-file manuscript.
- checkerboard_resource.pdf: vector figure; make_figure.py regenerates it using matplotlib.
- build_v6.sh: builds with cached Tectonic 0.17; conventional TeX Live alternative supported.
- verify_*.py and verify_*.js: inherited and new exact and sanity checks. checks/ contains fresh outputs. These finite checks do not establish the complete analytic proofs. NumPy used only for the labeled numerical sanity checks in verify_v4.py.
- AUDIT.md, build_verification.txt, SHA256SUMS: scope, audit and checksum documentation.

Recompile: ./build_v6.sh
Run checks: ./run_checks.sh
Verify extracted ZIP members: sha256sum -c SHA256SUMS
