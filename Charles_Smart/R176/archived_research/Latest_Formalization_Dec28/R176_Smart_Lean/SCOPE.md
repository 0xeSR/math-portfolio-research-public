# R176 payoff modulus converse: actual coordinate game, no extrema/transport interface

Fresh exact proof for the NECESSARY payoff-modulus proposition in the owner manuscript (copied as OWNER_SCOPE.tex). Prior SmartTight.lean dependency copied unchanged, not counted as new.

- TugGeometry.lean: 16 named theorems. Constructs nonnegative square root directly from order completeness, actual Euclidean coordinate distances, exact ball translation and displacement, exact straight-segment distance scaling, metric open domain/closure/boundary definitions, boundary crossing from a segment's supremum, and proof that a point at distance >epsilon from all actual boundary points has its entire closed step ball inside. No assumed ball transport, compactness or extrema.
- TugModulus.lean: 14 named theorems. Defines actual boundary-biased rho with interior maximum epsilon/distance and boundary actual distance, proves positive denominator for interior center, actual score sets and their least-upper-bound game equation. Derives actual value suprema directly from nondecreasing modulus and complete order (no attainment). Exact affine score supremum identities on full balls yield central difference; actual coordinate translations transport values. Principal actual_payoff_modulus_converse proves epsilon²(f(x)-f(y))≤4omega(dist(x,y)) and reverse at every pair of interior points with strict boundary clearance. payoff_jump_excludes_modulus gives exact obstruction for payoff jump 1 when 4omega<epsilon².

Both fresh modules compile warning-as-error and trust-zero Lean4.33, independently kernel checked with leanchecker. 30 fresh named declarations. Standard endpoint axioms only propext, Classical.choice, Quot.sound; receipts GEOMETRY_REPLAY_RECEIPT.txt and MODULUS_REPLAY_RECEIPT.txt.

Scope: actual finite-dimensional Euclidean coordinates over a generic complete ordered field, actual metric open domains and closure/boundary, actual score suprema equation. No named Mathlib Real or metric-space instantiation freshly replayed; no claim to prove PDE/game existence, original positive-comparison theorem, or broader positive/signed sufficiency interfaces. The modulus converse itself no longer assumes extrema attainment or translation existence. No publication or external novelty claim.

Replay:
  export LEAN_PATH=$PWD
  for m in SmartTight TugGeometry TugModulus; do lean -t0 -o "$m.olean" "$m.lean" && leanchecker "$m" || exit 1; done
