# Quantitative joint-rate sharpening: finite Schatten prefix suffices

The root-audited QUANTITATIVE_JOINT_RATE_UHLMANN.md bounds fitting weak-noise diamond forgetting at depth O[x+ν^-1 ln(2+ν^-1+x)], x=ln(n/(εη)), ν=1−||B||F²/3. Its local prefix need not reach operator norm dimension-uniformly: because suffix reset weight already decays exponentially in its depth, a sufficiently large fixed Schatten exponent absorbs the local Hilbert dimension factor. This improves the bound to
    d=O[x+ν^-1 ln(2/ν)]
with absolute constants and the same fitting restriction, for 0<ν<=ν0 sufficiently small. No improvement claimed to the ν^-1 ln(1/ν) margin bottleneck or previously stated restricted logarithmic joint regime. Credited Mele D2 and reconstructed moment growth are in LOCAL_HYPERCONTRACTIVE_RECONSTRUCTION.md.

Keep the entire suffix proof, including
    m=ceil(ν^-1 ln(240/ν)),
    Z_ℓ<=exp[C_2 ν^-1 ln(2/ν)−c_z ℓ],
local Uhlmann witness M positive bounded4, support J width k<=4ℓ+4m, independent prefix, E Trτ M<=sqrt(Z_ℓ). After terminal noise M1 positive bounded4 with ||M1||_(2,τ)^2<=4(1+b)^k Trτ M. The half diamond reset difference pointwise <=||Φ_T†M||op^(1/2). Localize prefix exactly as in root-audited note to artificial even ring K<=k+2T+O(1), K<n.

Use intermediate step of Mele D2's proof (or independent reconstruction Section3): after s=T−1 grouped incoming-noise backward steps and h=1+ν/(8 ln2),
    E ||P† M1||_(2h^s,τ)^2 <= ||M1||_(2,τ)^2.
Instead of choosing h^s>=K ln2, choose h^s>=H for large ABSOLUTE H (depending only c_z), i.e. s=ceil(ln H/ln h)=O(ν^-1). The final unitary preserves all Schatten norms. Finite-dimensional norm comparison gives
    E ||Φ_T† M||op² <= exp[K ln2/H] ||M1||_(2,τ)^2.
Condition on suffix and average, then Jensen as before:
    E half diamond(reset) <= [4 exp(K ln2/H) (1+b)^k sqrt(Z_ℓ)]^(1/4)
      <= const exp[K ln2/(4H)+ν(ℓ+m)+C_2 ν^-1 ln(2/ν)/8−c_z ℓ/8].
Choose ℓ>=max(m,T,1) sufficiently large, so K<=10ℓ+O(1) and ν(ℓ+m)<=2νℓ. Fix H large enough K ln2/(4H)<=c_z ℓ/32+O(1), e.g. H>=80 ln2/c_z; then choose ν0<=c_z/64. The exponent is <=−c_z ℓ/16+C_2 ν^-1 ln(2/ν)/8+O(1). Take ℓ=ceil[C (x+ν^-1 ln(2/ν))] with large absolute C, satisfying m,T inclusion. Telescope n/2 resets and factor2 actual baseline as in original proof, Markov yields half diamond<=ε with probability>=1−η. Fitting n>4ℓ+4m+2T+O(1). Total d=ℓ+T is the stated improved depth. Beyond fitting, parent serial amplification gives additional independent-block exponential forgetting under its conditions.

This saves prefix growth log(log n) for fixed noise (prefix now channel-dependent constant, independent n) and for variable ν improves explicit additive term, but does not yet reach ν≈1/log n at logarithmic total depth due the suffix margin. No priority or sharp cutoff claim.
