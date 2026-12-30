# General environment-ratio profile (fixed q)
Private R72 extension to CRITICAL_PROFILE.md, 27 December 2026. Requires independent audit of underlying centered-diagram proof. No historical priority claim.

Let K,M→∞ be arbitrary integer dimensions (not necessarily fixed powers), q≥1 fixed, and L composition of q independent Haar-Stinespring channels logical K→K with environment M. Put λ_n=M^q/K². Then:

* if λ_n→0, min-replacer half diamond→1 in probability;
* if λ_n→λ∈(0,∞), both min-replacer and tracial-replacer half diamond converge in probability to (1/2)∫|x−1| dMP_{1/λ}(x), where MP_c is the usual mean-one Marchenko–Pastur law of aspect ratio c (atom max(1−1/c,0) at0, density sqrt[(b−x)(x−a)]/(2π c x) on [a,b], a=(1−√c)^2,b=(1+√c)^2);
* if λ_n→∞, both min-replacer and tracial-replacer half diamond→0 in probability. In particular the earlier polylogarithmic slack in the Choi CP-dominance sufficient bound is not needed for mere diamond convergence.

These conclusions follow by the following exact modifications of the critical proof, with no growing-order moment arguments.

## Finite positive ratio
The exact Gaussian Wick formula after boundary normalization is a sum of weights

    K^(−E) λ_n^(−Σ_j |π_j|/q),

with the same nonnegative exponent E defined in CRITICAL_PROFILE. For fixed replica number and q, λ_n bounded away from 0 and ∞ gives uniformly bounded weights multiplying K^-E. E=0 diagrams are constant π geodesic to both boundaries. Ordinary p-moment limit is therefore Σ_{π geodesic id→γ_p} λ^(−|π|), precisely MP_{c=1/λ} moment via noncrossing partitions. Two-cycle variance diagrams factor, giving convergence in probability and same uniform integrability. The mixed-boundary T_p moments now have mean μ_p(K)→m_p(MP_c); isolated-block weight factorization and centered cancellation remain EXACT, because the unmodified M and K length exponents add on preserved components and the joining transposition correction is unchanged. For fixed even r>q+1, surviving diagram exponent E≥r/(q+1) and λ-factor bounded by constant depending only on q,p,r and ratio interval. Hence the same centered trace bound→0 gives operator partial trace powers converging to MP_c moments times identity. MP_c has bounded support b=(1+√c)^2 and moments≤b^p, so use L>b in polynomial tail approximation. Its only possible atom is at0, not1, hence same indicator witness around1 works. All diamond and uniform comparator arguments carry through, yielding half integral. Gaussian-Haar diamond transfer uses Gram concentration of S alone and M→∞, no max-Kraus union over M needed; norm error O_q(M^-1/2).

## Diverging ratio
If λ_n→∞, weights λ_n^(-Σ lengths/q)≤1 eventually. All E=0 diagrams vanish except the constant identity path (all lengths zero), giving ordinary moment limit1 for every p, measure δ_1, likewise second moments. Centered isolated-block cancellation still exact, hence operator partial trace powers→I. Polynomial approximation of |x−1| on [0,L] with L>1 and high-power tail using moment1 as bound gives normalized partial trace absolute value→0. Thus diamond upper from Choi CP split→0. This needs no quantitative rate of λ_n divergence, q fixed. Gaussian-Haar normalization still o(1). Min-replacer ≤tracial comparator.

## Vanishing ratio
For actual TP Haar composition normalized Choi J, rank≤R=M^q because Kraus products count at most M^q, even with dependencies. Each Haar channel has N(I)≤(1+O(M^-1/2))I w.h.p. by Gaussian S and output Gram T(I) estimates: S^-1≤(1+O(1/√M))I, N(I)=Σ G_i S^-1 G_i† bounded by that times T(I). Thus fixed-q composed output baseline σ=L(I/K)≤(1+o)I/K in PSD order by positivity. Let Q spectral projector of J onto eigenvalues≥a=1/(K√R). Weight excluded ≤R a=√R/K→0. Since J≥aQ, Tr_R Q≤σ/a≤(1+o)I/(K a). For any output comparator ω, Bell-probe replacer Choi ω⊗I/K has acceptance of Q at most (1/K)||Tr_R Q||∞≤(1+o)/(K² a)=(1+o)√R/K→0. Actual acceptance≥1−√R/K. Uniform test proves min-replacer half diamond→1, hence tracial same. No assumption of subspace rank below K, only R≪K² and baseline near tracial operator upper.

## Scope and prior
This extends strict-side and critical same-ratio proofs from earlier notes to full crossover profile fixed q. Standard MP law and single random-channel diamond calculations strongly prior (Nechita et al. arXiv:1612.00401), and random tensor-network MP geodesics prior. Need deep comparison for arbitrary q sequential channels, especially exact centered partial trace proof; no novelty claim. Full global Haar macro-layers only, not local elementary gate depth or arbitrary nonunital noise. No Lean verification or publication.
