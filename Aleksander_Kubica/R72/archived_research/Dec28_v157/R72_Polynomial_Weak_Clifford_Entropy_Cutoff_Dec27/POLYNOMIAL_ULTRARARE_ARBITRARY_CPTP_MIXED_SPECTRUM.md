# Polynomial ordinary noise plus arbitrary ultraweak noise: complete mixed information-spectrum law

December 28, 2026. Candidate bridge from the polynomial homogeneous exact entropy theorem to the arbitrary CPTP ultraweak information-spectrum theorem. New intermediate result: below threshold, a near-unitary noisy local random circuit has a **diamond-smooth Choi operator cap** at its Shannon entropy exponent, not merely Hilbert–Schmidt purity. It uses physical prefix smoothing of a CP clipping effect. This then composes with arbitrary ultraweak spectrum via Choi cap recursion. A separate useful lemma proves output-on-τ closeness whenever total squared local Choi impurities vanish, regardless of total entropy.

## 1. General output-on-τ lemma

Fix d,b, deterministic partial matching graph coverage and independent exact local pair 2-design gates as previous. Arbitrary deterministic CPTP local channels, local normalized Choi impurities p_i, with p_max→0 and Σ_i p_i²→0. Then

    E ||Φ(τ)−τ||_1 ≤ sqrt(exp(C_(d,b) Σ_i p_i²)−1) →0.

Proof for after-active grouped representation (as previous; initial/final treatment below). For active pair local dimension m=d², pair noise M=N_u⊗N_v CPTP. Its Hilbert-space operator norm uses normalized HS inner product τ_m(A†B). Superoperator Frobenius squared equals m² Tr J_M²≤m²: in orthonormal basis √m E_ab, sum squared normalized HS outputs equals Σ_ab Tr M(E_ab)†M(E_ab), which is exactly m² times normalized Choi purity. Since TP, τ_m M(I)=1, and local polar reduction gives ||N_i(I)−I||=O(p_i) even with arbitrary carrier (unitary conjugation preserves norm). Thus pair identity output squared norm ||M(I)||_(2,τ)^2=1+O((p_u+p_v)²), at least1 by Cauchy–Schwarz.

Fresh exact pair 2-design U twirls positive HS superoperator M* M under unitary conjugation representation. Identity sector eigenvalue exactly ||M(I)||². On traceless sector twirl scalar (Frobenius²−identity value)/(m²−1)≤1. Cross sectors zero because traceless conjugation representation irreducible and distinct from trivial. Therefore

    E_U [Ad_U* M* M Ad_U] ≤ [1+C(p_u+p_v)²] I_operator-space.

Tensor identity on other sites preserves this operator inequality for arbitrary entangled global operator X; conditional squared HS norm E|| (M Ad_U ⊗id)(X)||_(2,τ_global)²≤(1+C(p_u+p_v)²)||X||². Expose disjoint pairs sequentially and layers chronologically, using exact independence. Start X=I. Product bound yields E τ_global Φ(I)²≤exp(C Σ p_i²). Actual Φ TP fixes τ_global Φ(I)=1, hence normalized HS distance squared from identity is τ_global Φ(I)²−1. Trace distance of Φ(τ) from τ is normalized trace norm of Φ(I)−I, ≤normalized HS by scalar Cauchy–Schwarz, then Jensen. This proves.

For idle sites group ≤b deterministic channels after previous active gate; grouped impurity y=sum p+O((sum p)²), so Σ y²≤C_b Σ physical p². Dominant polar carriers moved to next active gate or final unitary; no effect on Frobenius bound or identity. Initial pre-first-active groups form product channel Γ, its output on identity squared normalized HS norm ≤Π_sites(1+C group_p²)≤exp(C Σ initial p²), since each grouped CPTP near unitary and normalized trace1. This is the starting HS bound in iteration, so no need assume np_max→0 for initial removal. Final unitary harmless. Pure unitary groups exact. This lemma is independent of entropy threshold or physical depth.

## 2. Diamond-smooth Choi OP cap at ordinary polynomial entropy BELOW saturation

Fix homogeneous arbitrary local CPTP N_n with p=n^(-β+o(1)), fixed β>1, same local exact-design circuit hypotheses, depth t p a→c0, a=ln1/p∼β ln n, c0∈(0,2 ln d)= (0,ln q/n). Then for every fixed δ∈(0,c0), with probability tending to one there exists CP subchannel Ψ≤_CP Φ such that

    ||Φ−Ψ||_diamond=o(1),       ||J_Ψ||∞≤exp[−(c0−δ)n].       (A)

Also E||Φτ−τ||1→0 by section 1 because total Σ p²=nt p²=Θ((n/a)p)→0. This lemma allows the subchannel depend on circuit gates, not physical history restriction.

Proof: reserve independent physical prefix Π of o(t) layers long enough for earlier complete fixed-witness smoothing lemma (e.g. block length m0=max(Cn,C ln a/(np)), r=O(ln a) blocks; T=r m0=o(t) for fixed β>1; prior resolvent + comparison-only binary clipping). This prefix lemma says any independent PSD cap1 witness M with τ M≤exp(−c n/a), c>0 fixed, satisfies ||Π† M||→0 in probability, uniformly witnesses. It uses actual physical prefix and no assumption on suffix channel. For all β>1 parameters as earlier: T/t=O(np a ln a+a (ln a)^2/n)→0, np→0, each comparison block enough distinguished pair fault volume; arbitrary CPTP local carrier, optional idle grouping as prior.

Actual suffix Λ still t_suffix p a→c0. Use previous noncentered positive stochastic-domination collision proof (TEMPORAL_REGULARITY_NONUNITAL_CENTERED.md and audited R72_GHOST_ENDPOINT_AND_LOGLOG_PREFIX_DEC28.md, or weighted no-density version). Retain unnormalized CP subchannel G of scalar canonical histories with count in [c_-S,c_+S], S=n/a, choose c0−δ/2<c_-<c0<c_+, plus temporal regularity. Expected omitted actual normalized Choi trace Tr J_(Λ−G)≤exp(−ΩS). This tail proof is valid below entropy because it is ordinary scalar count/regularity and expected normalized pattern trace1, independent of entropy saturation.

The noncentered purity proof's UN-SCALED estimate, valid for these typical counts also BELOW saturation, is

    E Tr J_G² ≤ (1+o(1))/q + exp[−c_- n+o(n)].

Justification from exact earlier cluster bounds: stochastic positive baseline weight≤1+O(S p) times 1/q; no-singleton term for counts k,l≥c_-S is p^floor((k+l)/2) exp(o(n)) ≤exp(−c_- n+o(n)), including overlap/one-sided/ghost compensation; ghost high-count tail g≥k_- unscaled (Cp)^k_- same exponent. Exactly-one singleton after q scaling ≤exp(−Ω(S ln1/(np))) (or bounded), so unscaled ≤o(1)/q; ≥2 singleton negligible q^-2 exp(O(S)). Above entropy assumption in prior theorem was needed only to make q times no-singleton term vanish, not for this inequality. Conditional rates and count normalizers unchanged. This is positive stochastic noncentered bound, no first-exit signed centered cancellation assumption needed. Since c0<ln q/n and c_-<c0, baseline q^-1 ≤exp(−c_- n).

Set r_n=exp[−(c0−δ)n]. Spectrally clip positive subnormalized J_G by J_clip=min(J_G,r_n I) (functional calculus). Defines CP G_clip≤_CP G. Its discarded trace≤Tr J_G²/r_n, so expected discarded trace≤exp(−Ω(n)) by gap c_->c0−δ/2. Define PSD effect witness M=(Λ−G_clip)†(I)≤I because Λ TP and CP difference. Normalized trace τ M=Tr J_(Λ−G_clip)≤exp(−ΩS) in expectation (bad history tail + spectral clipping tail). Markov gives τ M≤exp(−c S) on suffix-good probability1−o, independent prefix gates. Earlier fixed-witness smoothing yields ||Π† M||→0. Since CP diamond norm equals adjoint identity effect,

    ||ΛΠ−G_clip Π||_diamond=||Π† M||∞→0.

Set Ψ=G_clip Π, a CP subchannel of actual Φ=ΛΠ. Its Choi cap stays ≤r_n because precomposition Π^T on reference is CP unital (transpose Kraus operators, unital since Π TP):

    J_Ψ=(id⊗Π^T)(J_clip)≤r_n I.

Thus (A), independently of full saturation and no claim exact Choi max eigenvalue for untrimmed channel. Effect Ψ†(I)≤I and close I in op. This is operational smoothing of rare spectral tail, not an ordinary rank argument.

Separately low-count physical histories of whole ordinary stage (no prefix omission needed) with count≤(c0+δ)S give CP subchannel G_low≤Φ with normalized Choi mass→1 in probability and support rank≤exp[(c0+δ)n+o(n)], exactly prior entropy-converse heavy support proof. This will give below-threshold mixture lower.

## 3. Mixed theorem

Stage A ordinary homogeneous CPTP as section 2 (fixed β>1, c0 below saturation), independent native exact-design gates. Stage B arbitrary deterministic ultraweak local CPTP array and exact designs satisfying R72_ARBITRARY_CPTP_ULTRAWEAK_INFORMATION_SPECTRUM_DEC28.md, p_max,B=n^-ω(1), μ_B poly, count K_B≤deterministic K_n w.h.p with (K_n+1)ln n=o(n). Let I_B be full local Choi eigenvalue self-information scalar variable of stage B, and assume I_B/n⇒Y in distribution, with Pr[Y=2 ln d−c0]=0. Then actual composed channel Φ_B Φ_A all three complete half diamond distances converge in probability to

    Pr[c0+Y<2 ln d].

In particular if B is one or finitely many arbitrary nonunital rare stages at one or many sites, rates p=e^-α_j n and expected count λ_j, independent scalar count limits Poisson, then Y=Σ α_j Pois(λ_j). Exact nonresonant mixed polynomial+macrorare profile for arbitrary CPTP and arbitrary local exact designs, not merely Clifford/Pauli. No polynomial resonance/CLT claim.

### Upper

Fix small fixed δ>0. Work with high Stage-B scalar information I_B/n>2 ln d−c0+C δ, threshold slack. Coarse occupancy/class pattern proof of arbitrary CPTP ultraweak spectrum theorem gives favorable patterns probability1−o, actual normalized CP maps Ψ_P approximated in diamond o by nojump-free normalized jump compositions Φ_P^0, effects and outputs I+o expectation, independent of Stage-A gates. Each conditional high-information history except o(1) belongs to deterministic pattern with cap gain

    Σ g_i ≥ (2 ln d−c0+2δ)n

(take C large fixed, coarse pattern surprise and count log loss o(n), group/eigenmark info loss o(n); same proof using threshold ln q−c0 n instead of ln q). Raw tail class cap≥3 ln q more than enough. For fixed such pattern and on Stage-A smooth event (A), take initial Choi J_ΨA cap≤exp[−(c0−δ)n], effect≤I and near I. Section 6 of arbitrary CPTP spectrum proof applies to the subsequent fresh independent Stage-B bins with incoming CP Choi (reference marginal≤τ, not necessarily TP). All subsequent approximate effects stay≤(1+h)^B, and final effect nearI because prior Ψ_A effect nearI.

Strong Choi cap recursion starts R_0≤exp[−(c0−δ)n], so final cap≤(1+o)/q + (1+o) exp[−(c0−δ)n−Σ g_i] ≤(1+o)/q. Near-TP effect plus CP domination gives full diamond of Φ_P^0 Ψ_A−Rτ→0, uniformly high patterns. Restore actual ordinary stage Φ_A via diamond tail o and approximate rare map norm≈1 on good effects, restore actual normalized rare Ψ_P via diamond o; on cap/A failure bounded O(1) when effect good, superexp effect-failure penalty otherwise as previous. Thus actual high CP subchannel of composed channel approximates its scalar mass times Rτ in expected diamond. Remainder CP effect gives same mixture bound; limsup E δτ≤Pr[Y≤2 ln d−c0+Cδ], then δ↓0 and no boundary atom.

### Lower

Take ordinary G_low CP history subchannel rank≤exp[(c0+δ)n+o(n)], actual Choi mass→1. Select favorable Stage-B coarse patterns containing a binary history with I_B,Bern≤(2 ln d−c0−Cδ)n; each entire pattern then differs in self-info by≤K_n=o(n) because no tail class possible at such low info on favorable surprise, and full/grouped info transfer o_p(n). All these Stage-B patterns total scalar mass≥Pr[I_full,B/n≤2 ln d−c0−C'δ]−o. Number of all retained scalar location histories≤exp[(2 ln d−c0−Cδ)n+K_n], and their total Kraus range count multiplicative mark factor≤(d²−1)^K_n=exp(o(n)). Compose every such rare CP path with ordinary G_low; rank union of Choi support≤exp[(2 ln d−(C−1)δ)n+o(n)]<q e^-Ωn.

Actual Choi mass on this support ≥weighted trace of Ψ_P G_low for selected rare patterns, because all other physical CP terms positive. Each favorable normalized Ψ_P effect I+o in expected op, so Tr J_(Ψ_P G_low)=Tr[Ψ_P†(I) G_low(τ)]≥(1−small) Tr J_Glow. Weighted error o_p and ordinary trace→1. Hence actual mass≥selected scalar probability−o_p. Full actual output marginal can use deterministic cap exp[O(μ_A+μ_B)]τ with μ_A=O(n/ln n), μ_B=O(K_n+1)=o(n), so cap exp(o(n)). Same arbitrary-comparator high-eigenvalue trim with exponential support deficit Ω(n) yields uniform min lower ≥selected rare probability−o_p. Let δ↓0.

### Restart / τ

By section 1, Stage A output τ close (Σ local p²→0). Stage B output τ close by arbitrary CPTP spectrum theorem favorable effects argument, or section 1 because Σ p_B²≤pmax,B μ_B→0. TP contractivity gives composed output τ close. Thus actual restart distance differs from τ by o_p, and all min/restart/τ converge as stated.

## Scope and pending audit

This uses the new arbitrary CPTP ultraweak spectrum cap recursion candidate and prior root-audited ordinary exact entropy collision and physical prefix smoothing. The ordinary smoothed Choi cap lemma itself is new and works below saturation. The useful output squared-impurity HS lemma is standalone independent of the larger spectrum theorem. No arbitrary interleaving of polynomial and ultraweak scales in this note: stage ordinary precedes stage ultraweak; extending interleaving may require time-adaptive CP clipping each ordinary segment. No polynomial critical resonance, fixed-noise, historical priority, formal or external verification claim. AI-assisted research.


## Independent root written audit 01:34 UTC — PASS at ordered two-stage, nonresonant scope
HS pair contraction: superoperator Frobenius² exactly m² Tr J²≤m² with normalized basis; TP identity output trace fixed, canonical near-unitarity gives norm squared 1+O(p²), traceless twirl scalar ≤1 by Frobenius budget. Conditional global tensor operator HS inequality holds even for entangled operators, sequential product gives output tau bound. Empty/idle grouped maps and initial product channels preserve bound by ∑ group impurities²≤C_b∑ p².

Below-saturation smooth cap: earlier root audited GHOST_ENDPOINT_AND_LOGLOG_PREFIX §2 gives crowded tail exp(-omega(S)) via disjoint close pairs, nojump count tail exp(-Ω(S)); unscaled positive domination cluster estimate has baseline O(1)/q, no-singleton exp(-c_- n+o(n)), other terms o(1)/q. No use of above-saturation except in final previously q-scaled inference. CP clipping trace ≤purity/r_n and effect M≤I. Actual independent prefix parameters reserve o(t) for fixed beta>1 and prior resolvent fixed-witness smoothing maps small normalized trace exp(-Ω(S)) to small adjoint op norm. Precomposition by TP prefix yields reference transpose CP unital, hence Choi cap preserved. Thus subchannel Ψ≤CP Φ both cap and complete tail, works below expected entropy.

Append rare stage independent: initial partial Choi cap controlled, near-TP effect and reference upper τ suffice for same strong-bin recursion. Each high-gain normalized rare pattern cap≤(1+o)/q after ordinary exponent paid, effects near I; CP domination full reference, scalar average actual high subchannel and remainder effects. Heavy rank multiply ordinary low-count Kraus span and rare whole-pattern history+mark count; actual mass lower from near-TP rare effects and ordinary actual trace, deterministic output cap exp(o(n)) allows uniform arbitrary replacement trim. No resonance or arbitrary polynomial/ultraweak interleaving claim; no external priority/formal proof.
