# Hybrid Gaussian–compound-Poisson information-spectrum profile, including resonances

December 28, 2026. Candidate strengthening R72_TWO_SCALE_INFORMATION_SPECTRUM_POISSON_DEC28.md: exact critical-window behavior including resonances when the smaller noise information scale is mesoscopic rather than polynomial. This gives an explicit hybrid Gaussian and compound-Poisson law. All maps are native local Clifford/Pauli; no arbitrary-CPTP or polynomial-noise central-limit claim.

## Statement

Let n even, D=2^n, q=4^n, connected graph with deterministic constant edge-coverage full perfect matching schedule, independent uniform local Clifford gates. Use finitely many consecutive independent-noise stages. All stages have stochastic deterministic X unitary fault at ONE fixed site per layer; other sites identity noise. Ordinary/mesoscopic stage A uses p_A=e^(-a_n), with a_n=n^γ, 1/3<γ<1; define S=n/a_n, w=sqrt(n a_n), fixed 0<c0<ln4, z∈R, and depth

    T_A=floor[(c0 S+z sqrt(S))/p_A].

Then append J fixed macroscopic-rare stages j=1,…,J, each p_j=e^(-α_j n), α_j>0 fixed, depth T_j=floor(λ_j/p_j), λ_j>0 fixed. Gates in distinct stages independent. Let K_j be fault counts in rare stages, limiting independent Pois(λ_j). Define compound-Poisson information variable C=c0+Σ_j α_j K_j.

For the actual composed random channel, all three complete half diamond distances δ_min, δ_restart, δ_τ converge in probability to

    Pr[C<ln4] + Pr[C=ln4] Φ_G(−z/√c0),

where Φ_G is standard normal cumulative distribution function. In particular no nonresonance condition required: exact equality branches have Gaussian critical profile. If no count vector resonates, reduces to strict information-spectrum law. Total physical Choi entropy E_t/n→c0+Σ α_j λ_j; this expected value need not determine limit.

## 1. Uniform growing-count collision lemma for a single long rare-noise stage

Use previous exact Pauli propagation and diamond/TV facts. Consider one stage of T layers, fixed deterministic single-site X fault at each row, conditional scalar count k, uniform k-subset of [T]. Let μ_k input-frame Pauli label distribution random over ideal gates. Let ν be any independent incoming Pauli distribution (possibly random from preceding stages, conditioned on their gates), in its output frame. For k≥1, assume 2k=o(T^(1/2)) (will hold overwhelmingly) and L=ceil(C n) supplies entrywise error e^(−3n ln4) uniform on nonzero labels for any fresh interval ≥L by constant heatbath gap.

For independent uniform k-subsets E,F, overlap s, symmetric difference H size m=2(k−s), deterministic same mark implies all common labels cancel. Conditional s, H uniform m-subset. Overlap law Pr[s≥h]≤binom(k,h)(2k/T)^h for k=o(T), so each exact s probability ≤exp[O(k ln(k+2))] T^-s. In fact loose exponential constants suffice.

Partition sorted H at gaps>L, optional initial boundary cluster starts at time≤L. If some singleton nonboundary cluster exists, select latest cluster with nonzero internal aggregate; it is nonboundary. Internal cluster aggregate A_C is computed only from gates after its first time, as previous two-scale proof section 3. Condition on all cluster interiors; select latest nonzero, all later zero. Condition all earlier gates, independent incoming ν/labels. Fresh intercluster (or circuit-start) stretch ≥L before selected first time remains independent; aggregate label conditional on prior is uniform nonzero up to e^(−3n ln4), so any target collision probability≤1/(q−1)+e^(−3n ln4). This does not depend on k because only one such fresh gap used.

Bad time pattern no singleton nonboundary cluster: count choices by ordered cluster sizes ≤2^m, c nonboundary clusters ≤m/2; starts ≤T^c L^b with optional boundary b=0 or1; internal short gaps≤L each, total L^(m−c). Denominator binom(T,m)≥T^m/(2 m!) uniformly m≤2k under k²/T=o(1). Thus conditional bad probability≤2^(m+1) m! (L/T)^(m/2). Include m=0 bound1. Combine overlap law over s≤k, obtaining

    P_bad ≤ exp[−k ln T + k ln L + O(k ln(k+2))].

All constants fixed independent of k,n,T (up to harmless C^k factors). If k=0, no noise, take P_bad=1 and no uniform baseline term.

On bad pattern, for two independent labels X,Y drawn from ν, Pr[X+Y=w|ν]≤||ν||_2² for any independent target w; on good use uniform entry bound above. Therefore

    E ||ν*μ_k||_2²
      ≤ 1/(q−1)+e^(−3n ln4)+b_k E ||ν||_2²,
    b_k=exp[−k ln T+k ln L+O(k ln(k+2))], k≥1.     (1)

For k=0 actual convolution preserves incoming purity exactly. Output-frame rotation by the stage's ideal Clifford unitary preserves purity, so (1) may be iterated sequentially conditioning on prior stages. No independence of within-stage propagated labels assumed. Support size grows by ≤binom(T,k)≤T^k, exact every gate realization.

## 2. Mesoscopic count CLT and uniform information-resolution collision

Stage A count K_A∼Bin(T_A,p_A), mean μ_A=c0 S+z√S+o(1), variance~c0 S, S→∞. Standard triangular Bernoulli CLT (bounded individual centered terms, total variance→∞) gives

    Z_n=(a_n K_A−c0 n)/w  ⇒  N(z,c0).

Count is with high probability in [c0 S/2,2 c0 S] (or any fixed enlarged constants), so k=Θ(S) integer. Here ln T_A=a_n+O(ln n), L=O(n), and

    k ln(n+k)=O(S ln n)=o(w),

because γ>1/3 gives 1−γ<(1+γ)/2. Also k²/T_A→0 superpolynomially. Starting with pure error distribution δ0 of purity1, inequality (1) yields uniform over these typical k:

    E ||ν_{A,k}||_2²
      ≤1/(q−1)+e^(−3n ln4)+exp[−k a_n+o(w)].       (2)

Pointwise support size≤exp[k a_n+o(w)]. The o(w) is deterministic uniform over typical k. No temporal regularization or polynomial noise purity theorem needed here.

## 3. Iterate macroscopic stages, conditioned count vector

For rare stage j with fixed count k_j≥1, ln T_j=α_j n+O(1), so b_{k_j}=exp[−k_j α_j n+O(ln n)], and if k_j=0 purity unchanged. Each stage independent of previous gates; incoming output-frame error distribution can be arbitrary, apply (1), then rotate to new output frame. For fixed finite count vector k_1,…,k_J, iterating (1) after (2) gives uniformly typical k_A:

    E purity(total conditional Pauli distribution)
      ≤ q^-1(1+o(1)) + exp[−k_A a_n−Σ_j k_j α_j n + o(w)].       (3)

Explanation: each nonzero rare count has b_j→0 exponentially; the new baseline 1/(q−1)+e^(−3n ln4) plus all earlier baseline factors multiplied by b_j yields q^-1(1+o(1)) for fixed J. Zero-count stages only rotate, do not add baseline. Product of b_j times mesoscopic residual gives exponent in (3) with O(ln n) per fixed rare count, absorbed in o(w). The uniform o(1), o(w) are valid for each finite truncation of rare count vectors. Pointwise support rank≤exp[k_A a_n+Σ k_j α_j n+o(w)] by multiplying stage support bounds; even if convolution collisions reduce rank, this upper valid.

## 4. Complete upper/lower away from a shrinking information window

Fix η>0 and finite rare count cutoff Kmax, restrict k_A to typical range above. Define information I_n(k_A,k_vec)=a_n k_A+Σ α_j n k_j. Classify low if I_n≤n ln4−η w, high if I_n≥n ln4+η w, remaining window. Uniform high conditional half diamond to τ tends zero by (3) and exact Pauli TV relation:

    E δ_τ(high count vector) ≤(1/2) sqrt(q E purity−1)
                             ≤ o(1),

uniformly all typical k_A, finite rare vectors. Indeed residual exp[−η w+o(w)]→0. Convexity over scalar history counts gives upper of actual channel δ_τ by probability of non-high counts plus o(1) expected, tail counts bounded by 1.

For lower, for fixed gates take union span P of the conditional Choi supports from every LOW count choice in these truncations. Number of typical k_A choices O(S), finite rare vectors; ln(S)=o(w). Thus rank P≤q exp[−η w+o(w)]≤q e^(−η w/2). Actual Choi mass on P at least scalar probability of low counts, because all branches CP and support included. Output marginal exactly τ (all unital). For arbitrary comparator σ choose Q its eigenvalues >e^(η w/4)/D, so rank Q≤D e^(−η w/4), actual mass Q⊗I≤e^(−η w/4). Test effect P'=(I−Q⊗I)P(I−Q⊗I) retains Tr PJ−o(1) by gentle bound and has rank≤rank P; comparator σ⊗τ mass ≤rank P e^(ηw/4)/q≤e^(−ηw/4). Hence uniform min lower ≥scalar low count probability−o(1), for all fixed gates. This works even with only sublinear entropy margin η w; w→∞.

## 5. Limit of the information window and exact resonance

Rare counts Bin(T_j,p_j)→independent Poisson(λ_j) in TV, independent mesoscopic count (all scalar fault choices independent), so finite-truncated conditional count probabilities converge. For each fixed rare k_vec, write C_k=c0+Σ α_j k_j. Then

    I_n−n ln4=(C_k−ln4)n + w Z_n.

Since w/n=√(a_n/n)→0, for nonresonant C_k<ln4 low count probability→1, high→0; above reversed. For C_k=ln4, low probability→Pr[N(z,c0)≤−η], high→Pr[N(z,c0)≥η], by CLT and continuity. Finite-truncated scalar low/high probabilities bound min/restart/τ as in section 4. Let n→∞, then Kmax→∞ (Poisson finite tails), then η↓0. Normal is continuous, so lower and upper coincide at

    Pr[C<ln4] + Pr[C=ln4] Pr[N(z,c0)<0]
      = Pr[C<ln4] + Pr[C=ln4] Φ_G(−z/√c0).

Distances bounded [0,1], deterministic asymptotic lower and expectation upper imply convergence in probability of all three, δ_restart=δτ exactly. Multiple resonant rare count vectors may exist, but all share same Gaussian factor and finite number because α_j>0 fixed.

## 6. Supplied entropy and scope

Actual cumulative entropy of mesoscopic stage is T_A h(p_A)=μ_A[a_n+1+o(1)]=c0 n+z w+O(S), with O(S)=o(w) for γ>1/3. Each rare stage contributes λ_j α_j n+O(1), so mean entropy coefficient c0+Σ α_j λ_j. The random information spectrum contains macroscopic compound-Poisson fluctuations, plus Gaussian w-scale when macroscopic count vector hits resonance. Thus the exact reference-complete forgetting transition is a spectrum-tail law, not mean-entropy law. In particular resonance can interpolate between 0 and 1 on its scalar Poisson branch by varying z.

The assumption γ>1/3 ensures explicit cluster counting error o(w); no statement for γ≤1/3 or polynomial rates at resonance. This proof uses native local Clifford exact design gates, stochastic deterministic Pauli errors, finitely many consecutive stages, and constant edge coverage. Existing prior own ultraweak pure-scale Poisson/Gaussian notes are related special cases, but this proof combines scales including exact resonance and arbitrary comparator. Primary BHH moment mixing and prior Dalzell/average-contraction scope credited in two-scale note. Historical priority, external verification, and arbitrary non-Clifford extension remain unconfirmed. AI-assisted research.

