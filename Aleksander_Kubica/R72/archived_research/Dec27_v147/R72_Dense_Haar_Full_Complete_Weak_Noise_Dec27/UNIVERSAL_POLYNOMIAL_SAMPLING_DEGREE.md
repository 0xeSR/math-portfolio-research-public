# Fixed-noise universal polynomial-degree consequence for 1D random circuit sampling

2026-12-27. Conditional on self-contained universal fixed-noise coefficient proof. Not a new claim of polynomial simulability itself, which is prior. Scope even periodic alternating nearest-neighbor qubit pair architecture, independent exact two-design gates, fixed nonunitary noise. Nonuniform constants in specified fixed noise; no uniform vanishing-noise efficiency.

## Statement

For every fixed efficiently specifiable nonunitary qubit CPTP channel N, and random circuit architecture above of arbitrary depth L, on any efficiently specified product input with local measurement bases, there is a classical sampler with
    Pr_C[ TV(P_C,Q_C) ≤ ε ] ≥1−η,
and time at most
    K_N · (n L/(εη))^C
for ABSOLUTE exponent C, independent of fixed noise strength; K_N may depend arbitrarily on fixed noise, including effective constants/onset. Assume gate/noise/input/measurement entries obtainable to k bits in time polynomial in k with uniform exponent (as standard oracle/representation promise). Reading supplied gates counted polynomial in n,L. This is a nonuniform fixed-channel guarantee: no algorithmic bound on K_N as noise tends unitary, and no claim for noise strength supplied as varying parameter. Replacement trivial.

Prior: Mele-contributed Hexagon 2612.03973v2 (Dec22) Theorem2 already proves polynomial-time 1D sampling at every depth for every fixed nonunitary noise, with arithmetic complexity n·2^{O(b_cover p^-1 ln(n/(εη)))} where p=1−||B||F²/3. Their broader architecture and explicit p-dependent finite-size bound are stronger on other axes. Go et al arXiv:2612.34989v1 Theorem5(i) also polynomial 1D at fixed noise. Our candidate distinction is polynomial degree independent of arbitrary FIXED noise, using preceding universal coefficient (not historical priority).

## 1. Truncate circuit at absolute logarithmic coefficient

By SELF_CONTAINED_UNIVERSAL_PROOF.md, for fixed N there exist absolute C0 and noise-only additive C_N,onset such that suffix channel of length
    m=ceil(C0 ln(2n/(εη))+C_N)
has actual restart complete half diamond ≤ε/2 with probability≥1−η, provided fitting regime and n sufficiently large at fixed noise. Constants choose C_N to absorb noise-only prefactor and all onset requirements. If L≤m, simulate full circuit on given product input. If L>m and fit holds, discard prefix and simulate last m layers on product maximally mixed τ_n. On good event, composing suffix difference from replacer with prefix cannot increase diamond, and local measurement contracts trace distance, so resulting ideal suffix output distribution differs from full by TV≤ε/2. Gate draws of discarded prefix need no independence from probe in this bound.

If fitting fails, use exact full-state density simulation instead. Specifically universal proof requires n>c_fit m+O(margin_N) for some absolute c_fit and noise-only margin, and noise-only minimum n. If n bounded by a noise-only constant, full simulation 4^n cost absorbed into K_N. Otherwise failing fit implies m≥c n for absolute c>0 (after absorbing margin), hence ln(n/(εη))≥c' n after absorbing noise-only additive C_N. Thus 4^n≤(n/(εη))^C' with absolute C'; full density simulation polynomial in L,n,4^n has claimed form. Handles even exponentially tiny ε,η without silently using nonfitting exponential estimate. For depths beyond fit if good truncation fits, continued layers unnecessary because compare suffix itself; no uniform exponential-in-depth claim beyond fit.

## 2. 1D tensor network cost at retained logarithmic depth

For product input (or τ product restart), represent density as matrix product operator in local operator basis of dimension4. Nearest-neighbor two-qubit channel/two-qubit unitary superoperator has finite operator-Schmidt rank across site cut bounded by16 (view local Liouville matrix space dimension16), so applying gate across cut multiplies bond dimension by at most16. Local site noise does not increase bond. On chain each cut crossed by at most one gate per matching layer, on ring use two cuts to partition interval and same O(m) crossing count; direct tensor-network sweep contraction gives bond/intermediate dimension exp(O(m)) with absolute hidden constant. Sequentially compute probabilities of prefix measurement assignments y0,y1 by contracting known retained circuit with local effects and identities on unmeasured sites. At most 2n such contractions along sampled trajectory, each polynomial in n and exp(O(m)) (or reuse environments as prior). With m=C0 ln(n/(εη))+C_N, arithmetic operations ≤K_N (n/(εη))^C absolute degree. Full-state fallback likewise polynomial in n,L,4^n.

## 3. Finite precision with polynomial bit overhead

For rigorous approximate sampling, rather than assume exact real arithmetic, approximate all local channel/input/effect entries by dyadic rationals to k bits. Constant local dimensions imply each local map operator/diamond perturbation ≤C 2^-k for universal C; approximate maps need not exactly CPTP but norms≤1+δ0, so telescoping product of t local operations yields complete output trace error ≤t δ0(1+δ0)^t≤2tδ0 for tδ0 small (include input preparation and measurement maps similarly). For any prefix event its probability error thus at most target absolute ζ, by trace duality. Choose
    ζ= ε/[C_1 n 2^n],
    k=O(n + ln(n L/ε)),
ensuring t≤O(nL) so all prefix masses computed with absolute ≤ζ error (uniform over prefixes; deterministic property of same approximate tensor network). Even if approximate tensors produce signed probabilities, handle sampling as follows.

For prefix y, let approximate masses a_b(y) for children b=0,1; clip negative values to0 (does not increase absolute error to true nonnegative masses p(yb)). Normalize clipped pair to probabilities q(b|y), arbitrary if sum0. Let actual p(b|y)=p(yb)/p(y) when p(y)>0. Elementary normalization:
    p(y) TV(p(.|y),q(.|y)) ≤ C Σ_b |a_b(y)−p(yb)|.
Proof if clipped sum A>0, triangle on unnormalized vectors: ||p(yb)−p(y)a'_b/A||1≤||p−a'||1+|A−p(y)|≤2||p−a'||1; divide2. If A=0, Σ errors ≥p(y), TV≤1. Thus per-prefix weighted error ≤2ζ. Telescoping sequential distributions, TV between resulting sampler and ideal retained output ≤Σ_i Σ_{|y|=i} p(y) TV(conditionals)≤C n 2^n ζ≤ε/2 by chosen C1. This bound uses only absolute masses, no lower probability assumption. The sequential algorithm computes masses only along its actual sampled path; uniform analytic estimate sums hypothetical prefixes, not runtime.

Dyadic rational tensor contractions performed exactly with bit length polynomial in number of local tensors and chosen precision: common denominators multiply at most once per tensor, numerator absolute value bound by product of entry magnitudes times number of contracted index assignments, logarithm O(t(k+constant)); each intermediate tensor contraction similarly. Full density map multiplication dyadic rational bit lengths same poly(t,k,n). Rational normalization/random sampling can be exact with polynomial expected bit complexity (draw uniform integer by rejection with expected constant retries), or approximate coin to additional ε/(4n) tolerance deterministic bit budget. Thus bit precision/oracle overhead polynomial in n,L,1/ε with absolute degree, no blow-up from exponentially small probabilities. Noise-specific entry oracle promise as stated. Combine numerical TV≤ε/2 with good-event truncation≤ε/2 yields target high probability.

## Scope

This is a consequence of universal fixed-noise asymptotic complete forgetting proof, not an algorithm with uniform efficiency as γ→0 while n grows; noise-only multiplicative/additive constants may be enormous. Mele and Go prior polynomial sampling already credit tensor contraction and suffix truncation; only improved fixed-noise-independent polynomial exponent is candidate consequence. No sharp optimal exponent or practical runtime claim, no historical priority without review. AI-assisted research and writing.
