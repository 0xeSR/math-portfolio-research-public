# True two-scale noise: exact nonresonant information-spectrum law and failure of a total-entropy cutoff

December 28, 2026. Candidate theorem for native local random Clifford circuits with simultaneous order-n contributions to cumulative noise entropy from two radically different information scales. It demonstrates rigorously that the previous one-information-scale condition is substantive, not merely a proof artifact. The exact limit is a Poisson information-spectrum probability, not a step in total expected entropy. This is a mathematical candidate pending independent written audit; no historical priority or arbitrary non-Clifford assertion.

## Statement

Let n even, d=2, D=2^n, q=4^n, with connected graph and constant edge-coverage deterministic full perfect matching schedule (e.g. 1D periodic brickwork). Every pair gate independently uniform two-qubit Clifford, an exact unitary 2-design; gate sets in two consecutive stages independent. Noise is stochastic deterministic-nonidentity single-site Pauli X: N_p=(1−p)Id+p Ad_X, normalized Choi entropy h(p). All logarithms natural.

Stage A (ordinary noise): every site noisy every layer, p_A=n^(−β) for fixed β>1; depth t_A satisfying t_A p_A ln(1/p_A)→c0, where 0<c0<ln4.

Stage B (ultrarare noise): exactly one predetermined site noisy after each layer (other sites identity noise), p_B=exp(−α n), α>0 fixed, T_B=floor(λ/p_B), λ>0 fixed. Let K_B count actual rare faults, scalar Bin(T_B,p_B) independent of input and gates. Assume no integer k≥0 satisfies c0+kα=ln4.

Then the actual full channel Φ_B Φ_A has all three half diamond distances (infimum over any replacement channel, actual restart, τ replacement) converging in probability over gate draws to

    L = Pr[c0 + α K < ln4],     K ~ Poisson(λ).

Meanwhile cumulative sum of all local normalized Choi entropies divided by n tends to c0+αλ. Thus total expected entropy alone does not control the cutoff: if α>ln4−c0, L=e^(−λ) strictly between zero and one, regardless whether c0+αλ is below or above ln4. Both different-scale contributions are order n. For the same fixed total c>c0, taking α>ln4−c0 and varying α with λ=(c−c0)/α gives different exact limits at the same expected entropy. This is not a counterexample to the previous one-information-scale theorem: here the rare component makes Σ p_i ln_+(p_A/p_i)/n→αλ>0.

## 1. Clifford Pauli error representation and exact diamond / TV

Ignore irrelevant Pauli phases and use label group G=(Z_2)^(2n). For a fixed ideal Clifford circuit all realized Pauli faults can be propagated into one common frame; their net label is the sum of individual propagated labels. Thus conditional on the ideal gates, any input-independent mixture of histories is a Pauli channel P_ν up to fixed input/output unitary conjugations. For Pauli distributions μ,ν,

    (1/2)||P_μ−P_ν||_diamond = (1/2)||μ−ν||_1

because triangle gives upper (sum absolute weights times unitary channel diamond norm), and Bell input produces orthogonal pure Bell states indexed by Pauli label, giving equality. Uniform label distribution u_G yields R_τ. In particular all channels here unital, so actual restart comparator is τ.

Write Stage A in its output error frame P_ν Ad_{U_A}, Stage B conditioned on K_B=k in its input error frame Ad_{U_B} P_{μ_k}. Therefore conditional full channel Ad_{U_B} P_{μ_k*ν} Ad_{U_A}, the convolution in G. ν depends only stage-A gates, μ_k only stage-B gates; independent. Unitary frames preserve τ distance and Choi support rank (and infimal arbitrary comparator).

## 2. Ordinary-stage typical channel retains exact collision exponent BELOW entropy

Fix ε>0 sufficiently small with c0−ε>0. Put a_A=ln(1/p_A), S_A=n/a_A, and ordinary good histories count ℓ in [(c0−ε)S_A,(c0+ε)S_A] and temporal regularity as in previously internally audited TEMPORAL_REGULARITY_UNITAL_EXACT_BETA_ONE.md. The good-event probability tends to one uniformly over gate realizations, because all faults are independent scalar Pauli choices. Condition stage A on this event: its resulting output-frame Pauli distribution is ν_g, physical CPTP and unital. Actual stage A differs from this by o(1) half diamond, uniformly every gate circuit.

The cited collision theorem's unscaled bound (section 5 of that note) holds for any typical fixed count ℓ, NOT requiring c0 above entropy:

    q E Tr J_(ℓ,reg)^2 −1
       ≤(1+o(1)) [C^(2ℓ)/q + (C n p_A)^ℓ
                   + q (C p_A)^ℓ exp(o(n))].

The regularity proof uses only ℓ=Θ(S_A), fixed β>1, and (for lower exponent) uniform range; the requirement c0>ln4 appears only in the later deduction of mixing. Divide by q: since c0<ln4, ℓ a_A≥(c0−ε)n, ℓ=o(n), and np_A→0, each term and baseline together give

    E ||ν_(ℓ,reg)||_2² ≤ exp[−(c0−ε)n+o(n)].

Mix over typical ℓ using convexity of squared Euclidean norm, with deterministic conditional count weights independent of gates. Thus

    E_A ||ν_g||_2² ≤ exp[−(c0−ε)n+o(n)].              (A)

The support size of ν_g is at most number of retained physical histories ≤Σ_{ℓ≤(c0+ε)S_A} binom(n t_A,ℓ) ≤exp[(c0+ε)n+o(n)]. This uses fixed deterministic X mark per fault; any fixed finite mark set would add only exp(o(n)). This support bound holds for every fixed gate realization, regardless history collisions.

We will choose ε separately sufficiently small for finitely many nonresonant branches (eventually all below finite threshold and a finite high-k truncation). We may work with the conditioned ordinary stage and transfer back by o(1) half diamond via composition.

## 3. Rare-stage fixed-count collision with an arbitrary independent target

Set T=T_B, p_B=e^(−αn), so ln T=αn+O(1). Conditional K_B=k for fixed nonnegative integer k, rare fault locations uniform k-subset of {1,…,T} (one available site per row), mark fixed X. Let ideal Stage-B prefix unitary at row j be U_j (product of ideal gates from start through row j). Its propagated Pauli label in stage-B input frame is W_j=label(U_j† X_site U_j). Then μ_k is probability law of Σ_{j∈E} W_j for uniform k-subset E, conditional on all rare ideal gates.

Take independent rare subsets E,F, |E|=|F|=k. Common locations cancel in their relative label sum because deterministic mark X and characteristic two. Put s=|E∩F|, m=2(k−s), and H=E△F. Unconditionally Pr[s=s0]≤C_k T^(−s0) by counting overlap, and conditional s the set H uniform m-subset, by exchangeability. Take L=ceil(C_L n), with C_L large enough that exact Clifford Pauli-label transition on nonidentity labels over any L-layer stretch has deviation from uniform in each entry ≤e^(−3n ln4). This follows from prior constant edge-coverage heatbath spectral gap: ||E_g||≤κ^floor(g/b), choose C_L accordingly. Reverse chronological stretches also satisfy coverage and same norm; deterministic Clifford frames are permutations preserving uniform nonzero labels.

### Good rare time patterns

Sort H's m distinct times and split into clusters at every gap >L. A first cluster whose start time≤L is called boundary; all others are nonboundary. If no boundary, first cluster also has ≥L fresh layers from circuit start.

For cluster C with first time j0, consider aggregate relative label

    W_C = Σ_{j∈C} W_j
         = label(U_(j0)† A_C U_(j0)),

where A_C is Pauli (phase ignored) obtained by multiplying the fixed X mark at j0 and marks at later cluster times conjugated back through ideal gate stretches from j0 to those times. A_C is determined only by gates strictly AFTER j0 through this cluster's last time. Its identity/nonidentity status is independent of all prior gates and all gaps between clusters. A singleton cluster has A_C=X_site≠I.

Suppose H has at least one singleton nonboundary cluster. Condition on all internal cluster gate stretches; this fixes all A_C, without revealing the intercluster gaps (or initial fresh interval before a first nonboundary cluster). Select the latest cluster with A_C≠I; it is necessarily nonboundary because a nonboundary singleton exists. All later clusters have A_C=I and contribute exactly zero, regardless of all gate frames/gaps. Condition further on all gates up through the previous cluster's last time, if any, and all stage-A gates/errors, so all earlier cluster contributions and target are fixed. The selected cluster's first time is separated by >L from previous cluster end, or >L from circuit start when first nonboundary. This fresh gap remains independent of conditioned data. Back-propagating its fixed nonzero A_C through that fresh ideal gate stretch gives uniform nonidentity label up to entrywise e^(−3n ln4), conjugated by the fixed already-conditioned earlier frame. Hence for any independent target z∈G (in particular sum of two independent ordinary error labels),

    Pr_B[Σ_{j∈H} W_j=z | H and respective internal/earlier data]
       ≤ 1/(q−1)+e^(−3n ln4).                     (B)

No need independence of all propagated labels. Conditioning later zero cluster interiors creates no restriction on fresh gaps. The choice of latest nonzero cluster is determined before revealing its gap.

### Bad rare time patterns

If H has no singleton nonboundary cluster, every nonboundary cluster has ≥2 times; optional first boundary cluster may have any size. For fixed m>0 this time-pattern event has probability ≤C_m (L/T)^(m/2). Proof: choose ordered cluster sizes (≤2^m possibilities), number c of nonboundary clusters≤floor(m/2). Choose starts of c nonboundary clusters in ≤T^c ways; optional boundary starts in ≤L ways. Every internal short gap at most L. Total number of sorted time sets for any such composition≤T^c L^(m−c), including optional boundary (its start adds one L, internal gaps then m−c−1). Denominator binom(T,m)≥T^m/(2m!) for fixed m. Thus probability≤C_m(L/T)^(m−c)≤C_m(L/T)^(m/2). If m=0 use bound 1. Combined with overlap s probability≤C_k T^-s, summing s=0,…,k gives bad event probability≤C'_k(1+L)^k T^-k=exp(−kαn+o(n)) for fixed k≥1; for k=0 probability1.

## 4. Convolution collision upper and rare branch complete mixing

Let X,Y be independent labels with law ν_g conditional on stage-A gates; both independent rare gates and rare subsets. Conditional on any rare relative label z (whether or not uniform),

    Pr[X+Y=z | ν_g] = Σ_x ν_g(x) ν_g(z+x) ≤ ||ν_g||_2²

by Cauchy–Schwarz, uniformly z. Therefore on bad rare time patterns the collision probability of the total convolution is bounded by purity ν_g times their scalar probability (bad event depends only rare times, independent of A). On good time patterns use (B) for any fixed X,Y and ordinary gates. The squared Euclidean norm of convolution equals probability X+Y=Σ_{j∈H} W_j given all ideal gates, so averaging yields, with (A),

    E ||ν_g*μ_k||_2²
      ≤ 1/(q−1) + e^(−3n ln4)
         + exp[−(c0−ε+kα)n+o(n)]                    (C)

for fixed k≥1; k=0 has just (A) and is below threshold in stated c0 range. This inequality does not assume rare labels independent or globally uniform; finite-count clusters isolate the fresh gap, residual bad collisions paid by ordinary collision entropy.

If c0+kα>ln4 choose ε>0 smaller than its slack. Then q times (C) minus 1 tends zero, since q/(q−1)−1→0. Jensen and Cauchy–Schwarz give E TV(ν_g*μ_k,u_G)≤(1/2) sqrt(q E ||ν_g*μ_k||_2²−1)→0. By exact Pauli diamond / TV, conditioned rare k branch of stage B after conditioned ordinary stage therefore tends to replacement Rτ in expected half diamond, and similarly actual ordinary stage via o(1) perturbation. This proves full-reference upper for every fixed above-threshold rare count.

## 5. Below-threshold rare branches and arbitrary comparator lower

If c0+kα<ln4, ordinary good-stage support bound from section 2 and rare k-subset support≤binom(T,k) imply total Choi support of that branch rank ≤exp[(c0+ε+kα)n+o(n)], since fixed ideal Clifford unitary frames attach orthogonal Bell basis. All k below threshold form a finite set B_low. Nonresonance allows common ε>0 so max_(k∈B_low)(c0+ε+kα)<ln4. Let P projection on the union (span) of their conditioned ordinary-good Choi supports, for fixed ideal gates. Its rank≤exp[(ln4−δ)n] for some fixed δ>0 and all large n. The actual unconditioned channel J has Tr P J≥Pr_A[good] Pr[K_B∈B_low], because each such physical good history is included and all other positive branches only add mass. This holds pointwise gates. Since all maps unital, output marginal of actual Choi is τ exactly.

For any comparator σ, let Q project onto its output eigenvalues >e^(δn/2)/D. Rank Q≤D e^(−δn/2), so actual J mass on Q⊗I≤e^(−δn/2), uniformly σ. Use effect P'=(I−Q⊗I)P(I−Q⊗I), rank≤rank P, 0≤P'≤I. Gentle projection inequality controls |Tr P'J−Tr PJ|≤2 sqrt(Tr(Q⊗I)J)=o(1). Comparator mass

    Tr P'(σ⊗τ) ≤ rank(P') e^(δn/2)/q ≤ e^(−δn/2).

Thus Bell-input trace distance to every replacement, uniformly σ, ≥Pr[K_B∈B_low]−o(1). Gives δ_min lower; restart and τ no smaller.

For upper, triangle/convexity over rare counts and each fixed high-k branch's expected τ half diamond→0. Truncate K_B≤Kmax; finitely many above-threshold branches use (C), nonresonance ensures positive slack; bound all omitted count probabilities by 1. Bin(T,p_B)→Poisson(λ) in TV by standard Poisson approximation (T p_B→λ, T p_B²→0); choose Kmax→∞ after n, giving limsup expected δτ≤Pr[K∈B_low]. The deterministic lower bound on δ_min and bounded distances 0≤δ_min≤δ_restart=δτ≤1 imply convergence in probability of all three to that Poisson probability (or direct Markov on excess above lower). Exact theorem.

## 6. Information-spectrum and total-entropy failure

E_A/n=t_A h(p_A)→c0 because all n sites each layer. E_B/n=T h(p_B)/n→αλ. Ordinary histories typical self-information/n→c0; rare conditional k histories have self-information/n→kα (each event cost αn, nojump term O(1)), so combined information spectrum tends c0+α Poisson(λ). The theorem identifies complete forgetting distance as its mass strictly below the Bell dimension entropy ln4, at nonresonance.

Example c0=ln4/2. Choose α=2 ln4. Then for λ=1/8, total entropy coefficient c0+αλ=3ln4/4<ln4 but limit e^(-1/8)<1. For λ=1, total coefficient 5ln4/2>ln4 but limit e^-1>0. At any fixed total coefficient c>c0, choose two distinct α>ln4−c0 with λ=(c−c0)/α, yielding different limits despite same total expected entropy. Rare component has macroscopic fluctuation in supplied randomness; one-information-scale proof excluded precisely this.

Primary literature comparison: targeted search again identified Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 measured-output white-noise approximation (not complete channel cutoff), and average contraction arXiv:2508.08214 ensemble average (not arbitrary-reference worst-case). BHH arXiv:1208.0692 local moment mixing credited; earlier own ultraweak pure-scale Poisson case does not combine ordinary collision entropy. No definitive novelty claim. Scope local Clifford/Pauli, staged independent deterministic rates, nonresonant finite Poisson parameter; no arbitrary CPTP or critical-resonance claim. AI-assisted research.


## Independent root mathematical audit, December 28 01:04 UTC — PASS at exact stated scope
- Below-threshold input collision estimate: reproduced the three terms in the earlier fixed-count temporal-regularity bound, divided by q=4^n; for c0<ln4 the dominant term is at most exp[-(c0-epsilon)n+o(n)]. Conditional typical count mixture is convex, weights independent of ideal gates. Count support bound follows binomial n t choose ell and ln((nt)/ell)=ln(1/p_A)+O(1). No assumption of ordinary-stage mixing.
- Distinct time labels cancel over characteristic 2 with deterministic X. Conditional overlap s gives uniform symmetric difference by permutation symmetry. Internal cluster gates determine aggregate Pauli and whether zero independently of prior and intercluster gates. Latest nonzero cluster conditional on a nonboundary singleton remains nonboundary; condition earlier gates, all cluster interiors, but not its fresh gap. Its nonzero direction is within entrywise exp(-3n ln4) of uniform nonzero under the previously established constant-coverage Clifford second moment gap. Later zero clusters contribute zero independent of frame. Thus upper bound hits arbitrary fixed independent target, not requiring mutual independence of propagated labels.
- Bad patterns: optional first boundary cluster contributes one bounded start, all other clusters have at least two events if no nonboundary singleton. At c nonboundary clusters count <=T^c L^(m-c), c<=m/2. Combined overlap bound and m=2(k-s) yield T^-k poly(n)^k for fixed k. Bad contribution is multiplied by independent ordinary-stage squared norm, by shift Cauchy-Schwarz. Uniform baseline 1/(q-1) and residual errors in (C) correctly scaled by q.
- Below entropy support ranks across finitely many rare counts are exponentially small relative to q. Output marginal tau for actual unital channel, heavy output eigenvalue trimming and gentle projection produce a witness uniform over arbitrary replacement sigma, even sigma depending on gates. Convex high-count upper plus Poisson TV convergence yields exact all-reference infimum, restart and tau profile. Nonresonance necessary for this proof, expected entropy counterexample valid. This is internal mathematical verification conditional on standard spectral gap and preceding collision theorem; no external historical priority, Lean or arbitrary non-Clifford claim.
