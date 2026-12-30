# ISMP2003-DEGENERATE-DELTA — uniform primal accuracy threshold for degenerate LPs
Complete deterministic extension of the threshold δ anticipated in Spielman–Teng, Smoothed Analysis of Termination of Linear Programming Algorithms, author manuscript p.8 (https://cs-www.cs.yale.edu/homes/spielman/PAPERS/ismp.pdf#page=8).

Every feasible finite-dimensional nonnegative-variable LP with bounded objective has an attained optimum and a positive uniform capped objective-gap threshold δ_ext. No primal/dual uniqueness or bounded optimal face is required. The exact Euclidean slack-prefix projection algorithm checks at most m+n+1 distinct candidates for m structural and n nonnegativity constraints; its actual maximizing choice and every maximizing tie are optimal whenever the given feasible point lies within this threshold. Actual dual certificate is derived rather than assumed and not an algorithm input.
- Nine strict Lean modules and independent final kernel verification; principal endpoints: ISMPDegenerateRound.source_degenerate_delta_exact, source_degenerate_delta, candidates_card_exact, extended_delta_bounded_feasible, feasible_bounded_attains.
- Distinct historical source extension, not a new source count. No smoothed distribution or runtime bound; ISMP2003 all-status conditional runtime is a separate unresolved research lane. Ye's earlier projection termination framework credited. No priority guarantee.

**Zenodo preprint:** [10.5281/zenodo.25792857](https://doi.org/10.5281/zenodo.25792857).
