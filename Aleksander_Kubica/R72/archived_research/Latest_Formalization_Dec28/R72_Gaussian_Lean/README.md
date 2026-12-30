# R72 — Gaussian forgetting discrete proof formalization, pass 4

Status: **219 fresh named scoped theorems in twelve Lean 4.33.0 Std-only modules**.
All source modules passed strict compilation (`lean -t 0 -DwarningAsError=true`)
and separate replay by the official `leanchecker` kernel replay utility.
This is not an alternative kernel or external mathematical review; see REPLAY.log
and SHA256SUMS. The axiom report lists only foundational Lean axioms
(propext, Classical.choice, Quot.sound), or no axioms; no sorryAx or custom
axioms. No original Mathlib quantum or probability theorem library was replayed.

## Exact scope

- **HardCore.lean** (11): integer-weight hard-core partition and constrained
  partition recursions on arbitrary finite Boolean availability lists; cooldown
  monotonicity and positivity; joint inclusion bound for any forced subset;
  available-site upper, lower and uniform second-order difference from
  Bernoulli (a/(a+b)). Weights are integer numerators; positive rational
  activities (a/b) are interpreted by cross multiplication.
- **Coupling.lean** (15): exact maximal Bernoulli coupling; generic adapted
  finite state tree mass, mismatch-cost and predictable-potential bounds.
  Complete finite hard-core coupling cost under exact local conditional
  probability inequalities (`hc_cost`) and fixed rational denominator D.
  Cooldown charge proves the cost of random exclusions is quadratic,
  while fixed externally prohibited sites contribute q/D each.
  HardCoreBridge now constructs a finite common denominator explicitly
  and instantiates the theorem, rather than leaving this a written interface.
- **HardCoreBridge.lean** (30): exact common denominator constructed from
  the suffix partition product and activity denominators; recursive explicit
  maximal coupling; both word marginals and total mass formally proved.
  Principal finite theorem `complete_finite_coupling` has no abstract
  validity hypothesis: for every nonnegative integer a, positive b and
  arbitrary finite availability mask, it proves the actual hard-core
  occupation law and iid Bernoulli a/(a+b) law as marginals, with
  expected Hamming discrepancy at most
  (N[2(a/b)^2+2(a/(a+b))^2] + B a/(a+b)) where B is the number of
  forbidden sites. All fractions expressed by positive denominator
  cross multiplication in Lean.
- **CountCDF.lean** (24): exact weighted outcomes, path count closeness,
  moment identity and CDF shift inequality for arbitrary finite adapted
  trees, marginal statistic equivalence and direct integrated
  `hard_iid_cdf` theorem for original hard-core and iid integer-weight CDFs.
  For positive integer shift δ, each CDF is at most the other at threshold
  k+δ plus the expected Hamming budget divided by δ.
  This is an actual finite CLT transfer certificate, not a proof of any
  Gaussian limit or of the entropy/Gram random correction.
- **Renewal.lean** (4): arbitrary finite truncation of the weighted stopped
  renewal product with success/failure masses g,f; upper bound C^s whenever
  f/D+(g/D)/C≤1, cross-multiplication. Top-subset product domination by the
  product of all (1+eta x) factors; no assumption of independent selected
  cluster locations in that pointwise inequality.
- **SignedPaths.lean** (18): exact noncommutative signed H+E expansion and
  entry/exit path balance on arbitrary finite two-state paths, including
  a directed-entry integer factorization on closed paths; coefficients
  may now vary by transition index and both state labels. The generic
  `arbitrary_operator_expansion` proves the expansion for any abstract
  distributive noncommuting operator algebra (law premises), with a
  concrete signed integer 2x2 matrix instance. No actual quantum
  covariance maps, Haar gap or positivity premise instantiated here.
- **DefectBudget.lean** (6): arbitrary-order scalar recurrence and exact
  defect-only product amplification; normal steps carry factor one.
  Positivity/trace-norm inequalities reducing operator dynamics to this
  recurrence are written, not formalized.

- **Clipping.lean** (17): exact branch-word enumeration, centered
  second moment r·2^r, finite Chebyshev bound on poor cap mass 4/r,
  high/low exponent recurrence with total low-loss budget, and the
  integrated `discrete_clipping` target guarantee for sufficiently many
  gains. Low losses/gains are integer proxies for log-trace exponents.
  The actual spectral splitting and operational resolvent comparison remain
  external.
- **GramAlgebra.lean** (34): generic finite star-scalar algebra with
  explicit ring-like law hypotheses and a concrete exact complex-rational
  instance. Proves four-index Choi/Gram trace-square identity, trace
  equality, exact matched Stinespring cross-Choi environment rotation,
  finite projected trace and heavy capture when the trace-test operator
  fixes all chosen Kraus vectors. No existence/rank of a projector,
  PSD, spectral entropy, trace-norm bounds or irrational complex
  spectral theory is proved by these algebra certificates.

- **PauliHeatbath.lean** (15): constructive exact reachability of
  every nonzero binary/general local-label configuration from every other
  on the nearest-neighbor path, for alphabet q>1 and length≥2.
  This verifies the support combinatorics, not the stochastic spectral gap,
  full brickwork schedule embedding or physical 2-design moment identity.
- **PauliBell.lean** (31): actual finite integer-amplitude quantum endpoint.
  All-n Walsh character orthogonality, n-qubit Bell-vector orthogonality,
  Bell-projector completeness over the full two-register basis, and exact
  Pauli action on the standard entangled input. The complete finite
  `finite_pauli_discrimination` theorem proves the upper for every
  bounded integer response (arbitrary common denominator in the auxiliary
  bound), and exhibits the explicit complete Bell measurement attaining
  the signed-probability total variation for any equal-total signed
  integer numerators. This is the finite operational discrimination
  endpoint underlying the prior exact Pauli diamond/TV result;
  analytic identification with the complete complex-space diamond norm
  and extension from rational response scalars remain external.
- **PauliFourier.lean** (14): actual all-dimension finite binary-label
  Fourier algebra; exact XOR translation, character homomorphism,
  convolution transform, polarized Parseval/Plancherel, and product law
  of every character coefficient of an arbitrary ordered convolution
  of independently propagated Pauli-error laws. Signed integer weights,
  normalized rational probabilities by clearing denominators.
  The physical Clifford-conjugation-to-label reduction and subsequent
  analytic mixed-norm bounds remain external.

## Manuscript linkage and gaps

The written audited R72 theorem for fixed local dimension, periodic
brickwork independent exact 2-design gates, homogeneous arbitrary CPTP
noise with Choi impurity p, a=Theta(log n), and n²p=o(a²) is treated in the
source notes named R72_GENERAL_CPTP_GRAM_FULL_N2P_LOG_SQUARED_DEC28.md,
R72_GENERAL_CPTP_GRAM_BETA_TWO_ARBITRARY_COEFFICIENT_DEC28.md,
R72_GENERAL_CPTP_GRAM_FULL_SMALL_LOG_COEFFICIENT_DEC28.md,
R72_SUBPOLYNOMIAL_TRACE_PREFIX_RESOLVER_ANY_U_DEC28.md,
and R72_GENERAL_CPTP_QUENCHED_COUNT_GAUSSIAN_LOWER_DEC28.md.

These modules certify finite algebraic/scalar components, not the
principal asymptotic Gaussian channel theorem. Still written/external:
Choi/Kraus spectral representation and polar correction (only finite
Gram/Choi identities and environment rotation verified); Gram covariance
and entropy rate bounds; 2-design moment gap, trace-norm one-sided
covariance, and endpoint conditional independence; random renewal
domination from raw microcluster counts; quenched count CLT, iid Gaussian limit and scalar information
correction limits (only exact finite CDF transfer is Lean-verified),
and all uniform asymptotic bookkeeping; resolvent
martingale, physical prefix CP clipping, operational diamond and
reference-complete lower/upper bound. These are not inferred from the
Lean certificates. No claim of mathematical priority or external
verification.

Rerun: set PATH to Lean 4.33.0 distribution bin, run ./replay.sh.
