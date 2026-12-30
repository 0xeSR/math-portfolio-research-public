# R72: dense Haar weak-noise reference-complete local-output forgetting for every fixed nonunitary qubit channel

2026-12-27. Written proof pending independent audit. Native dense unrestricted Haar gates and arbitrary weak fixed microscopic noise, but output is a contiguous local interval, not the full system. Includes exact obstruction to upgrading from all reduced channels by locality alone. No historical priority claim.

## Theorem

Consider even N-site periodic chain, alternating perfect matchings of nearest-neighbor bonds, independent full U(4) Haar gates each layer, followed by any fixed nonunitary single-qubit CPTP channel N_chan at every site. Let Φ_t denote realized circuit. Write Bloch affine map x→Bx+b and set
    r=(||B||_F²+||b||_2²)/3<1,   a=−ln r.
If r=0 channel is maximally mixed replacement, immediate. For r∈(0,1), there exists finite T(a) such that for all t≥T(a) and any contiguous interval A of k output sites satisfying k≤t and k ln4≤a(t−1)/8, its reduced channel Ψ_A=Tr_(A^c) Φ_t obeys
    E[½||Ψ_A−R_(Ψ_A(τ_N))||diamond]
      ≤ min(1,(3t/2) exp[−a(t−1)/8]).
This bounds full trace norm on A plus arbitrary external reference, with input on the entire N-site system, even chosen after all gates. In fact the bound before using constraint on k is (3t/2)4^k exp[−a(t−1)/4] for all k≤t and t≥T(a). Thus for any fixed k and fixed arbitrarily weak noise, exponentially fast native-local complete forgetting of reduced output channel, and also for k a sufficiently small noise-dependent fraction of t. If desired union bound over N contiguous translated intervals yields simultaneously all such local reduced channels small at logarithmic depth. This does NOT assert global complete forgetting.

For amplitude damping any fixed γ∈(0,1), B diag(sqrt(1−γ),sqrt(1−γ),1−γ), b=(0,0,γ), gives
    r=[2(1−γ)+(1−γ)^2+γ²]/3
      =1−(4γ−2γ²)/3<1.
Hence all weak AD strengths covered for reduced output. No optimal coefficient or uniform vanishing-noise rate: T(a) from proof may be very large as a→0.

## 1. Exact forward-in-backward-time covariance, uniform axes per support

For Hermitian Heisenberg observable O, expand in N-qubit Pauli strings with normalized trace inner product, O=Σ_P v_P P with real coefficients. Start with one Pauli P supported on interval A. Each backward physical layer applies (N_chan†)^⊗N then independent Haar pair adjoints on one matching. Noise adjoint acts
    N_chan†(I)=I,   N_chan†(σ_α)=b_α I+Σ_β B_(αβ) σ_β.
A nontrivial input label α can become identity or a nontrivial label; identity cannot become nontrivial. For each α the sum of its squared outgoing coefficients
    q_α=b_α²+Σ_β B_(αβ)²≤1,
since N_chan† is unital CP contraction, and Hermitian qubit operator b_α I+B_row·σ has op norm |b_α|+||B_row||≤1.

Independent Haar adjoint pair twirls yield exact diagonal coefficient covariance E v_P v_Q=0 for P≠Q after each matching (as in dense lower note), using traceless 15-dimensional second moment E O_(ij) O_(kl)=δ_ik δ_jl/15; identity fixed, cross mean zero. This is true conditional on earlier backward gates. For any incoming coefficient distribution with diagonal second moments, deterministic noise gives outgoing diagonal second moments as positive sum of squared coefficient transition weights. Haar then redistributes each traceless pair label uniformly among its 15 possibilities and identity pair stays identity, so overall squared weight transition is positive. Crucially, conditioned on any resulting support S (set of nonidentity sites), squared weights are uniform over its 3^|S| possible Pauli-axis labelings: on each active pair Haar uniform 15 induces uniform conditional labels on each fixed support pattern, independently on disjoint pairs; sums over arbitrary incoming labels preserve this factor. Thus support mass after every completed Haar backward layer has exact positive Markov-like recursion, with next noise applied to support S by independently averaging the three equally weighted axes on each occupied site. For inactive sites only identity remains. Average total outgoing squared coefficient mass per occupied site equals
    r=(q_1+q_2+q_3)/3=(||B||_F²+||b||²)/3.
Haar redistribution preserves total squared mass. Hence support transition kernel K_j(S,S') for every subsequent backward layer has row sum exactly r^|S| (or ≤ if using a restriction), and empty support remains empty. First backward layer from deterministic initial Pauli axes has row sum ≤1 rather than r^|S|; after it uniform conditional axes hold. This is an exact positive second-moment transfer, not an assumption of independent physical Pauli trajectories.

To see r<1 for every nonunitary qubit CPTP, Bloch ball positivity implies |Bx+b|≤1 for unit x, average over sphere gives ||B||_F²/3+||b||²≤1. Thus r≤1−(2/3)||b||²<1 if b≠0. If b=0, singular values of B≤1 by trace-distance contraction on antipodal states; equality ||B||_F²=3 forces all singular values1, B orthogonal. SO(3) rotations are unitary conjugations, determinant−1 is transpose composed with unitary and not CP. Hence nonunitary unital channel has strict inequality too.

## 2. Bounded-speed ancestry imposes harmonic spacetime damping

For a support transition in one backward layer, every occupied output site of S' must be within distance≤1 of some occupied input site S: noise can delete but not create support, and matching Haar pair can only move/create within a pair that was nontrivial after noise. In particular final support nonempty means every earlier support is nonempty, since identity support is absorbing.

Let t≥2, support path S_0,...,S_t starting with fixed local nonidentity Pauli; after first layer S_1 conditional axes uniform. For path ending |S_t|=w>0, for each k'=1,...,t−1, final support lies in union of radius-k' graph balls around S_(t−k'), each ball size≤2k'+1 even on periodic finite chain. Therefore
    |S_(t−k')|≥w/(2k'+1).
Every S_j for j=1,...,t−1 also nonempty. Summing yields path cost
    Σ_(j=1)^(t−1)|S_j| ≥ max(t−1,w H_t),
    H_t=Σ_(k'=1)^(t−1) 1/(2k'+1)→∞ ~½ ln t.
Normalize each positive support kernel row by r^|S| to make stochastic (if r>0); first backward row total≤1. For any set of paths ending weight w, original second-moment path weight =normalized path probability times r^(Σ active count after first layer), so total at most r^max(t−1,w H_t). No union bound over individual paths needed. In particular for final Pauli coefficients,
    Σ_(Q: |supp Q|=w) E v_Q² ≤ exp[−a max(t−1,w H_t)].                (1)
All final support lies within t-neighborhood of original interval A, of size m≤min(N,k+2t)≤3t when k≤t.

## 3. From support-resolved second moments to uniform operator norm

For fixed starting local Pauli P≠I, Cauchy-Schwarz and Jensen over coefficients yield
    E Σ_(Q≠I)|v_Q|
      ≤ Σ_(w=1)^m sqrt[ binom(m,w) 3^w · exp(−a max(t−1,w H_t)) ].    (2)
We bound this uniformly in k≤t, m≤3t, P. Choose fixed δ∈(0,1) small such that δ ln(18euler/δ)≤a/2, possible as δ→0. Here euler denotes base of natural logarithms. Put T=t−1. For w≤δ T, m≤3t≤6T for t≥2, standard binomial bound gives
    ln[binom(m,w)3^w]≤w ln(3euler m/w)≤w ln(18euler T/w)
      ≤δ T ln(18euler/δ)≤a T/2.
Monotonicity of x ln(18euler T/x) on 0<x≤δT used. Then summand ≤exp(−a T/4) by cost≥T.

For w>δ T, use binom(m,w)3^w≤4^m≤exp(6T ln4). Cost≥w H_t≥δ T H_t. For sufficiently large t depending only a and chosen δ, a δ H_t≥6 ln4+a/2, so again summand≤exp(−a T/4). Therefore
    E Σ_(Q≠I)|v_Q| ≤3t exp[−a(t−1)/4]                         (3)
for all t≥T(a), uniform every initial local Pauli P. This harmonic ancestry estimate avoids multiplying second moment by full light-cone Hilbert dimension without support resolution, which would fail weak noise.

For each realized circuit, write Φ_t†(P)=v_I(P) I+Σ_(Q≠I) v_Q(P)Q, so nonidentity part op norm≤Σ|v_Q(P)|. The corresponding scalar v_I(P)=Tr[τ_N Φ_t†(P)]=Tr[P Φ_t(τ_N)] is exactly restart baseline expectation, not a possibly biased tracial approximation.

## 4. Complete reduced-output diamond, supremum prior to expectation

Fix realized circuit and arbitrary finite reference R. For any Hermitian contraction O on A⊗R expand in local Pauli basis
    O=Σ_(P_A) P_A⊗O_(P_A),  O_(P_A)=2^(−k) Tr_A[(P_A⊗I)O].
Each operator coefficient has op norm≤1: (P_A⊗I)O norm≤1, normalized partial trace is unital CP contraction on all operators. Embed P_A with identity on A^c; identity Pauli contributes no channel-vs-restart difference. Then
    ||[(Ψ_A†−R_(Ψ_Aτ_N)†)⊗id_R](O)||op
      ≤Σ_(P_A≠I) ||Φ_t†(P_A⊗I)−v_I(P_A)I||op ||O_(P_A)||op
      ≤Σ_(P_A≠I) Σ_(Q≠I)|v_Q(P_A)|.
This final scalar depends only realized gates, not O or reference. Thus it controls complete diamond for EVERY probe: trace norm duality for Hermitian output difference and arbitrary density input/reference; channel difference diamond norm equals supremum over density probes. Taking expectation AFTER this deterministic supremum and using (3) gives
    E[½||Ψ_A−R_(Ψ_Aτ_N)||diamond]
      ≤(3t/2)(4^k−1)exp[−a(t−1)/4].
With k ln4≤a(t−1)/8 simplify to claimed bound. Markov and union bound over at most N contiguous intervals of fixed k gives simultaneous upper if t≥C(a) ln(N/(εη)) and k within indicated growth range, absorbing poly(t). No assumption inputs independent of gates or mixed output reference dimension bounded.

## 5. Exact obstruction to global inference from all local marginals

Local reduced-channel complete forgetting alone does not imply global full diamond even for constant-depth spatially local CPTP circuits. Example even cycle: first dephase every site in computational basis. Then in two matching layers apply independent random pair flips: on each edge e=(i,i+1), independently apply X_i X_(i+1) with probability1/2 or identity with probability1/2 (CPTP mixture). All edge flips commute. On classical input x∈F2^N, output y_i=x_i+r_(i−1)+r_i mod2, with independent uniform edge coins r. The cycle incidence linear map r→mask has kernel the two constant edge strings (each equality r_(i−1)=r_i), rank N−1, image precisely all even-parity masks (sum coordinates0 and same dimension). Therefore conditional output uniform on parity coset determined by input parity. For every proper subset A of sites, its marginal is uniform independent of x (each partial assignment has 2^(N−|A|−1) completions of either parity). Since initial dephasing yields arbitrary classical-quantum blocks Σ_x |x><x|⊗ρ_x, marginal A plus reference is exactly uniform_A⊗Σ_x ρ_x for every input, hence all proper reduced channels are exact replacers in diamond. Yet two classical inputs of different parity yield orthogonal global output distributions, trace distance1; by triangle at least one has trace distance≥1/2 from any comparator, so min global half diamond≥1/2. This channel uses local random pair flips and dephasing, NOT independent full Haar and fixed AD, so not a counterexample to actual Haar forgetting conjecture. It proves that marginal bounds and locality by themselves cannot justify a global diamond upper; a global correlation or stronger influence control is necessary.

## Scope and prior

Dense unrestricted full Haar qubit pair gates, all fixed nonunitary channels including arbitrarily weak AD, arbitrary complete input/reference, output restricted to contiguous interval. Need a genuinely global step to settle full-system diamond. Go–Jeong–Oh–Lim arXiv:2612.34989v1 Theorem1 bounds fixed circuit-independent input measured global TV; Corollary2 under small bias n b²≤g ln n and specified depth/dissipation gives measured suffix forgetting. Our reduced quantum outputs with arbitrary complete probes are operationally stronger in one respect and spatially restricted in another; no implication either way. Support second-moment transfer strongly related prior; harmonic ancestry + support-resolved ℓ1 and complete observable coefficient argument is candidate deduction, historical priority unestablished. No Lean verification, no sharp rate claim. AI-assisted research and writing.
