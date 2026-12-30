# Simpler universal asymptotic coefficient: tagged reset weight + Kadison–Schwarz local prefix

2026-12-27. This supplement replaces the percolation-dependent prefix argument of UNIVERSAL_ASYMPTOTIC_COEFFICIENT.md by an elementary deduction from its tagged suffix estimate. Hence the universal fixed-noise logarithmic upper coefficient can be proved without external oriented percolation results, conditional on independent audit of tagged profile. Main Θ(logN) theorem and earlier refinements remain valid separately.

## 1. One-reset squared Hilbert–Schmidt dependence bound

Let Φ_t be t full matching/noise layers on even periodic 1D ring. Assume Nsites sufficiently large that enlarged forward cones of length t and fixed noise-dependent margin m0 fit (2t+4m0<Nsites). For any first-layer pair A, use same exact outside-operation reordering of main theorem:
    Φ_t=(Φ_C⊗id_Ic) ◦ Λ_A,
where I final enlarged forward cone wires, Φ_C contains only inside gates and noises with idle dormant wires, Λ_A all outside ops reordered before inside (outside ops never touch A). D_A complete depolarizing reset on pair commutes Λ_A. Independent inside gates and outside gates as before. For ANY output Pauli string P on full system, factor P=P_I⊗P_Ic (Pauli on cone and complement). Its Heisenberg input dependence on pair A is
    L_A(P)=(id−D_A)† Φ_t†(P)
          =Λ_A†( L_(P_I)⊗P_Ic ),
    L_(P_I)=(id−D_A)† Φ_C†(P_I).
All Hermitian. Since Λ_A† unital CP, Kadison–Schwarz gives
    [Λ_A†(L_(P_I)⊗P_Ic)]²
       ≤Λ_A†( L_(P_I)²⊗I_Ic ),
because P_Ic Hermitian unitary (square identity). Taking normalized trace on full input system τ_Nsites,
    ||L_A(P)||_(2,τ)²
       ≤Tr[Λ_A(τ_Nsites)_I L_(P_I)²]
       ≤Tr[Λ_A(τ_Nsites)_I Q_C],
where Q_C=Σ_(all cone output Pauli Q) L_Q² PSD (previous source reset proof). The prep marginal here computed from τ and outside ops ONLY, independent of all inside cone gates. Conditional on outside, E_C Q_C=Z_t I exactly, so
    E ||L_A(P)||_(2,τ)² ≤ Z_t.                            (K1)
No factor for input dimension, and no probe assumption: this is directly an average normalized Hilbert–Schmidt quantity of realized derivative. It uses actual Haar/2-design cone structure, not generic locality alone.

For fixed local output P supported on contiguous interval of k≤t sites, Φ_t†(P) supported on t-neighborhood of that interval (unital noise adjoints and local gates), width m≤k+2t≤3t. Expand in full input Paulis Φ_t†(P)=Σ_Q v_Q Q. For each pair A of first matching, L_A(P) removes exactly terms trivial on A; normalized HS squared equals Σ_(Q nonidentity on A)|v_Q|². Sum over all pairs that intersect backward support interval. Every globally nonidentity Q in Φ_t†(P) appears in at least one such sum (first matching covers all sites), and there are at most3t such pairs. Pairs outside interval derivative0. Thus by (K1)
    Σ_(Q≠I) E |v_Q|² ≤ 3t Z_t.                          (K2)
This is the missing direct local second-moment improvement; no oriented percolation or stochastic Heisenberg death growth needed.

## 2. Combine tagged suffix estimate with harmonic final support

For weak fixed dissipation ν∈(0,ν0], UNIVERSAL_ASYMPTOTIC_COEFFICIENT.md Sections1–4 prove using tagged background factorization and elementary no-deletion front growth
    Z_t ≤ K_Nchannel exp(−c_tag t)
with absolute c_tag>0 uniform sufficiently weak noise (noise-only prefactor and margin). All proof uses qubit bias bound, exact pair heatbath and ordinary positive profile margin, no external percolation. Then (K2) bounds total nonidentity squared coefficient mass ≤3t K_Nchannel e^-c_tag t≤exp(−c_tag t/2) once t sufficiently large depending channel.

Independently prior exact Heisenberg support-path harmonic estimate gives for weight w>0
    Σ_(|supp Q|=w) E |v_Q|² ≤ exp[−a w H_t], 
    a=−ln[(||B||F²+||b||²)/3]>0, H_t=Σ_(j=1)^(t−1)1/(2j+1)→∞.
This holds all fixed nonunitary qubit noise (no birth from identity, axis-averaged active mass r<1). Combine with total bound as min:
    Σ_(|supp Q|=w) E |v_Q|² ≤ exp[−max(c_tag t/2,a w H_t)].
Now prior support-resolved Cauchy-Schwarz converts to absolute local ℓ1 exponent: count labels weight w in m≤3t support ≤binom(m,w)3^w. For w≤δ t choose absolute δ small so δ ln(9euler/δ)≤c_tag/4, then sqrt count times total squared-mass bound≤e^-c_tag t/8. For w>δt count≤4^(3t), harmonic term eventually aδ H_t≥3ln4+c_tag/4 for every fixed a>0 (noise-dependent onset), same bound each. Sum ≤3t e^-c_tag t/8. For arbitrary Hermitian contraction on local output interval of k sites plus external reference, expand into ≤4^k Pauli terms with operator coefficients norm≤1; deterministic circuit-specific ℓ1 bound controls complete adjoint difference from actual restart before optimizing probe. Hence local prefix complete error satisfies
    E e_J(t) ≤3t 4^k exp(−c_tag t/8)                       (K3)
for k≤t, t≥noise-dependent onset, and enlarged forward cone fitting condition t≪Nsites. This is uniform over all reference systems and circuit-dependent probes, no percolation dependency.

## 3. Universal full logarithmic coefficient

For weak fixed ν, use tagged suffix absolute Z_ℓ and improved local prefix rate (K3) in main two-stage reset proof. Choose T=ceil(C0 ℓ) with ABSOLUTE C0 sufficiently large so c_tag C0/8>6ln4+c_tag+1 (constant choice not optimized), and ℓ large depending noise so k_J≤T. Require Nsites>2T+4m0 as well as suffix cone fitting; holds eventually for t=O(log Nsites) at any fixed noise. Uniform diamond reset supremum squared ≤Tr σ_I Q_C+4·4^m_c e_J. Expectation ≤Z_ℓ+4·4^m_c E e_J, with m_c+k_J≤6ℓ+8m0. Thus per-pair expected complete reset error≤K_noise e^-c' ℓ absolute c'>0. Telescope all pairs and compare actual restart, gives E global half diamond≤K_noise Nsites e^-c' ℓ with total depth (C0+1)ℓ. Channels ν≥ν0 use prior compactness argument in UNIVERSAL_ASYMPTOTIC_COEFFICIENT.md Section6 (ordinary Go margin rate and harmonic local exponent uniform absolute there). Hence universal fixed-noise asymptotic coefficient holds entirely with elementary exact support and operator inequalities, modulo independent audit of tagged conditional profile. No external oriented percolation theorem required for this simplified proof.

All scope/caveats from universal coefficient note: periodic even ring, independent Haar or exact unitary 2-designs, no sharp cutoff constant, no uniform vanishing-noise joint limit, arbitrary noise-only prefactors/onset allowed. Open chain noise-dependent upper established separately; absolute coefficient near open edges not claimed. This proof does NOT follow from marginal forgetting alone: the Haar forward reset structure and Kadison bound are the additional global/conditional mechanism. AI-assisted research and writing.
