# Improved weak-amplitude-damping logarithmic-depth coefficient via exact support-front growth

2026-12-27. Supplement to dense full complete theorem. Improves dependence of sufficient logarithmic-depth coefficient on small fixed AD strength γ, not sharp cutoff. Periodic ring (so all matching rows full), exact independent 2-designs also valid. All asymptotics in N at each fixed γ; onset may deteriorate extremely badly as γ↓0.

## Statement

For sufficiently small fixed γ>0, the full-system expected diamond forgetting theorem on even periodic ring can choose sufficient asymptotic depth coefficient
    d ≤ C γ^(-3/2) [ln(1/γ)]^(-1/2) ln(N/(εη)) + C_γ
for fixed/inverse-polynomial targets ε,η and sufficiently large N (or more precisely choose d satisfying this order, with noise-dependent additive/onset constants and fitting cones). Universal C for sufficiently small γ; C_γ finite not controlled uniformly here. This improves direct previous proof's O(γ^-2) logarithmic coefficient. It is NOT a uniform joint γ_N→0 result and not exact optimal coefficient.

## 1. Normalized Heisenberg support process for AD

After each full Haar matching, squared Pauli weights uniform over axes at fixed support. For AD γ, total average squared outgoing per occupied site under noise adjoint is
    r=1−(4γ−2γ²)/3,
    a=−ln r ~ (4/3)γ.
Identity death mass per occupied site (average over axes) =γ²/3, nonidentity surviving mass u=1−(4γ−γ²)/3. Divide positive support row by r^|S| to normalize. The transition becomes classical stochastic: independently delete each occupied site with probability
    p=γ²/(3r)=O(γ²),
then every matching pair with any surviving occupied site is independently replaced by a random nonempty support on its two sites, probabilities left-only1/5,right-only1/5,both3/5; empty pair stays empty. Exact support weights follow from two-copy Haar axis averaging and TP/unital adjoint identity behavior. The nonempty weight evolution is this normalized process multiplied along trajectory by r^(total occupied spacetime count), dropping paths reaching empty (empty absorbing). This is a mathematical second-moment process, not physical noise trajectory.

The normalized process is attractive under set inclusion: couple independent deletion masks sitewise and random nonempty pair support choices pairwise, using same randomness for both starting sets. If S⊆T, after deletions inclusion remains; a pair active in both receives same chosen support, active only in larger gives inclusion, both inactive trivial. Thus trajectories preserve inclusion. Consequently for any nonempty starting S and chosen singleton s⊆S, expectation of r^area on S path with final nonempty ≤ expectation of r^area on singleton path (without requiring singleton survival). This uniformity permits fixed-length block iteration even when main process starts with large or dispersed support.

## 2. Exact no-deletion front law from singleton

Study normalized support process with p=0 on infinite alternating chain, starting singleton (equivalently periodic ring large enough that its ≤L-layer cone does not wrap). At any time, condition on leftmost and rightmost occupied sites: endpoints occupied, every site strictly between independently Bernoulli(3/4), all exterior empty. Prove by induction. Initially trivial. If both endpoints occupy same pair gate, after update support in that pair nonempty; interval has at most two sites, no interior. Otherwise front gates distinct. Any gate strictly between them has independent Bernoulli(3/4) input bits; its empty probability1/16, and conditional nonempty product law probabilities (1/5,1/5,3/5), exactly the gate's heatbath law. Thus output of each interior gate again product Bernoulli(3/4), independent across gates and front gates. Each front gate active deterministically. Its outward wire occupied with probability4/5; conditional outward occupied, inward wire occupied with probability (3/5)/(4/5)=3/4, and independent of outputs of other gates. If outward wire empty, inward wire necessarily occupied and outward exterior. Therefore conditional new endpoints, all interior bits independent Bernoulli(3/4); mixing over previous endpoints preserves same product conditional law. Handles gates adjacent, width1 or2, and either matching phase.

Let D_j be distance between centers of matching gates containing the current left and right endpoints just before next row j+1. Centers grid spacing2, D_0=0 from singleton. If front gates distinct, each outermost output endpoint chooses outward wire probability4/5 independently across two front gates, else inward. Since next matching shifted by one site, corresponding next gate center moves outward by1 or inward by1. Thus D_(j+1)−D_j is sum of two independent ±1 increments with +prob4/5. If D_j=2 and both inward, next centers coincide (0), never negative. If D_j=0, both endpoints in same gate; update chooses both wires with prob3/5, hence next centers distance2, or singleton with prob2/5 and remain0.

Compare with reflected random walk W_0=0, W_(j+1)=max(0,W_j+ξ_j) for iid ξ=sum of two independent ±1 with plus probability3/4. For D>0 true increment distribution stochastically dominates ξ (4/5>3/4); at D=0 true +2 probability3/5≥(3/4)²=9/16, so true next dominates max(0,ξ). Also transition of comparison walk monotone in current position. Hence by conditional quantile coupling D_j≥W_j≥Σ_(i<j) ξ_i. Mean ξ=1, bounded increments; Hoeffding gives Pr(D_j< j/2)≤e^−c j. Endpoint site distance differs from center distance by at most1, so conditional on D_j≥j/2 there are at least j/2−2 interior sites for large j. By conditional iid Bernoulli(3/4) and Chernoff, Pr(|S_j|<c' j)≤C e^−c j for universal c,c',C>0. For every j∈[L/2,L−1], union bound gives with probability≥1−C' e^−c'' L all sizes≥c' L/2. Thus occupied spacetime count over L steps obeys
    Pr(area_L < c_1 L²) ≤ C_1 exp(−c_2 L)                 (A1)
for sufficiently large L, universal constants. This is elementary exact Haar support growth without external percolation theorem.

## 3. Block damping improved rate for small γ

Couple singleton process with deletions p to no-deletion version using same pair heatbath choices, plus independent deletion masks. If no deletion mask triggers anywhere in the singleton's potential L-step light cone, paths identical; number of site/time positions ≤C L², so failure probability≤C p L² by union bound (over potential positions, whether occupied or not). On no failure and no-deletion area≥c_1 L², damping ≤e^(−a c_1 L²). Thus for ANY starting nonempty support (using attraction above), normalized path weighted row mass ending nonempty bounded by
    f_L ≤ C p L² + C_1 e^(−c_2 L) + e^(−a c_1 L²).        (A2)
This holds uniformly both alternating phases, ring N>2L+O(1) to unwrap singleton cone. It deliberately counts all potential deletion masks as bad; no unsupported robustness of fronts with deaths.

Choose L=ceil(sqrt(A ln(1/γ)/γ)) with universal A sufficiently large that a c_1 L²≥2 ln(1/γ) for small γ (a~4γ/3). Since p=O(γ²), (A2) gives f_L≤C γ ln(1/γ), hence f_L≤γ^(1/2)<1 for all sufficiently small γ. Define θ_γ=ln(1/f_L)/L (or use f_L upper γ^1/2 to define guaranteed exponent). Then
    θ_γ ≥ c_3 sqrt(γ ln(1/γ)).
Iterate L-step positive nonempty kernel bound; each block starts any nonempty support, empty absorbing, so total squared mass on paths remaining nonempty after t−1 normalized steps (first layer separate row≤1) bounded by
    f_L^floor((t−1)/L) ≤f_L^(-1) e^(−θ_γ(t−1)).
For t sufficiently large depending γ absorb prefactor into e^(−θ_γ(t−1)/2). In parallel the earlier harmonic ancestry bound remains exact using r^area and bounded spatial speed, so for final support weight w,
    total expected squared mass ≤ exp[−max(θ_γ(t−1)/2, a w H_t)],
with H_t~½ ln t. This simultaneously uses improved elapsed-time damping and original final-size damping, not multiplying incomparable probability events.

## 4. Improved local complete prefix estimate

For starting Pauli on output interval k≤t, final cone size m≤3t. Cauchy-Schwarz over final labels gives expected ℓ1 nonidentity sum ≤Σ_w sqrt[binom(m,w)3^w exp(−max(θ_γ(t−1)/2,a w H_t))]. Split w≤δ(t−1) with δ small enough δ ln(18euler/δ)≤θ_γ/4, yielding each summand≤e^(−θ_γ(t−1)/8); for larger w count≤exp(6(t−1)ln4), harmonic a δ H_t eventually≥6ln4+θ_γ/4 at fixed γ, same bound. Then expansion of arbitrary local output+reference observables as prior theorem gives
    E e_J(prefix t) ≤3t 4^k e^(−θ_γ(t−1)/8)                (A3)
for t≥T_γ, k≤t, all contiguous output intervals and arbitrary complete input probes. This is uniform over circuit-dependent inputs; only expected deterministic Pauli ℓ1 bound used.

## 5. Consequence for global logarithmic upper coefficient

Cone reset weight from Go reconstruction has u=1−(4γ−γ²)/3, g=1+γ², B2=u(2g+3u)/5. Taylor at γ=0:
    1−B2=(32/15)γ+O(γ²),
    s_*²=1+(g²−1)/(1−B2)=1+(15/16)γ+O(γ²),
    u s_*²=1−(19/48)γ+O(γ²).
Choose margin m_0(γ) so s_m²−s_*²≤cγ, using exact linear recurrence error =B2^m(16−s_*²) and choose small fixed c<19/96 (for small γ, u≤1). Then λ=u s_m²≤1−c_4γ for universal c_4>0, and s_m<5/2. Margin finite O(γ^-1 ln(1/γ)); its huge constants affect additive/onset terms, not asymptotic ln N coefficient at fixed γ. Hence cone Z_ℓ≤K_γ exp(−c_5 γ ℓ) (absorb factor ℓ in noise-dependent K).

In main proof's reset supremum estimate, replace prefix rate a/4 by θ_γ/8 in (A3). Choose T=ceil(C_γ' ℓ) with C_γ'=O(1/θ_γ) so θ_γ C_γ'/8>6ln4+c_5γ+1, ensuring whole preparation support k≤T for large ℓ and worst Q norm factor beaten (fixed margin absorbed constants). Then expected full actual-restart half diamond≤K_γ' N exp(−c_6 γ ℓ). Taking ℓ≈(1/(c_6 γ)) ln(N/(εη)) plus noise-only additive constants, total depth coefficient (C_γ'+1)/(c_6 γ)=O(1/(γ θ_γ))=O(γ^-3/2 /sqrt ln(1/γ)). No claim uniform if γ varies with N (prefix onset T_γ can blow up and cones/margins may fail fitting). Exact design gates suffice because support second moments only.

This improvement is over our direct two-stage proof constants, not asserted optimal, and no external novelty claim. AI-assisted research and writing.
