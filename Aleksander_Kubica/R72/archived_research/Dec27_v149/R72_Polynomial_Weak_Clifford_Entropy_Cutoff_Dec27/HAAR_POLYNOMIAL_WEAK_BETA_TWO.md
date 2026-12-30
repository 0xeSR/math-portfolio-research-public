# Full Haar polynomial entropy cutoff at p=o(n^-2): exponential conditional Choi error

This sharpens HAAR_POLYNOMIAL_WEAK_BETA_THREE.md. The same complete-diamond theorem for periodic 1D independent local Haar/exact 2-design binary Pauli Z noise holds under
    a=ln(1/p)=o(n),     n² p→0,
instead of n³p→0. Hence all fixed polynomial p=n^-β, β>2, now genuinely non-Clifford as well. No β<=2 or general nonunital claim. New observation: above entropy, the suffix *conditioned on typical fault counts* has exponentially small expected Choi trace error, and the matrix smoothing prefix can exploit its exponentially small conditional mean using a matrix Chernoff parameter θ proportional to n. This drops sample-size requirement from≫n to≫1 after global moment spacing.

## 1. Preserve overlap-weighted singleton spectral errors

In SPECTRAL_CLUSTER_BETA_TWO.md Sections4–5, for difference size 2r, r>=1, the conditional collision bound can be kept quantitatively as
    Pr[collision|r] <= 1/q + (1/q)[C^(2r)/q + (C r/ℓ)^r] + (C r/M)^r,
where q=4^n, M=nℓ for suffix depth ℓ, absolute C>1; k_max=o(n), ℓ≫n, k_max n/ℓ<=1/2. Indeed ≥2 singleton Q clusters' q-scaled deviation bounded C^(2r)/q; exactly1 singleton q-scaled bound (C r/ℓ)^r; non-singleton pair-dominance count (C r/M)^r. Do not take coarse uniform bound η_n before overlap averaging.

For original overlap s=k−r probability <=binom(k,s)(2k/M)^s. Weighted exactly-one-singleton sum obeys
    Σ_{s=0}^{k−1} binom(k,s)(2k/M)^s [C(k−s)/ℓ]^(k−s)
       <= (C' k/ℓ)^k
because M>=ℓ, k−s<=k and binomial sum ≤2^k. ≥2 singleton contribution <=C^(2k)/q; no-singleton and identical histories as before <=(C' k/M)^k. Thus normalized conditional Choi purity in actual Haar/exact-design circuit (relative-unitary covariance identity in preceding note Section1) has improved bound
    q E Tr J_k²−1 <= C^(2k)/q + (C' k/ℓ)^k + q(C' k/M)^k.       (1)
All normalization exact; baseline 1/q contribution over r>=1 at most1/q.

## 2. Exponentially small Choi trace for typical-count channel

Assume ℓ p a→c>ln4 and n²p→0. Choose fixed c_-,c_+ with ln4<c_-<c<c_+ and typical count interval k∈[c_- n/a,c_+n/a], integers. This has physical binomial probability 1−o(1), variance<=mean~c n/a→∞. Uniformly in interval k=o(n), k n/ℓ=O(n²p)→0, M/k=Θ(1/p) and k/ℓ=Θ(n p). Every RHS term of (1) decays exponentially in n:
- C^(2k)/q=exp[−n ln4+o(n)];
- ln[(C'k/ℓ)^k]=−k(a−ln n)+O(k)≤−(k a)/2+O(k)≤−Ω(n), since a−2ln n→∞;
- ln[q(C'k/M)^k]=n ln4−k a+O(k)≤−Ω(n), by c_->ln4.
Hence E||J_k−I/q||_1²<=exp(−c_0 n) for some c_0>0 depending only chosen entropy slack, uniformly typical k for large n. Let Λ_good be CPTP unital suffix channel normalized conditional on that typical event (mixture of the J_k with deterministic weights renormalized). Convexity and Jensen imply E||J_good−I/q||_1<=exp(−c_0 n/2). Actual full suffix differs from Λ_good by half diamond ≤Pr[K atypical]=o(1), deterministically every gate realization, since both channels mixtures of unitary paths and conditioning weights independent input. We pay this tail separately; do not mix it into small Choi trace witness.

Align Stinespring isometries of Λ_good and Rτ via Uhlmann on Bell, as in prior note Section3. Positive M≤4I independent prefix, Tr_τ M≤||J_good−I/q||_1. Markov over suffix gives event
    Tr_τ M <= exp(−c_1 n)
with probability 1−exp(−Ω(n)), e.g. c_1=c_0/4. As before pointwise complete half diamond of (Λ_good−Rτ)Π <=||Π†M||op^(1/2) for arbitrary prefix Π.

## 3. Exponentially small trace permits large-θ matrix smoothing

Use preceding note Section4 one-fault bin adjoint, m layers and L=Cn moment stretch spacing (BHH + constant alternating contraction). For each fixed site and residue class of backward fault rows, M' conjugated by outside fixed unitaries (trace unchanged), X_r=Ad_(W_r P W_r†)(M') positive≤4I and conditional mean <=μ I, μ<=C exp(−c_1 n) on suffix-good event. This CP mean estimate is multiplicative in Trτ M', not an additive q^-2 times operator norm: (1+δ)R0 CP order is supported entirely on traceless Choi sector, so bound exactly C Trτ M' I.

Take θ=c_1 n/8, thus 4θ=c_1 n/2. Scalar convex secant e^(θ X)<=I+[(e^(4θ)−1)/4]X gives conditional mgf <=exp[g_n]I with
    g_n= μ (e^(4θ)−1)/4 <= C' exp(−c_1 n/2).
Golden–Thompson conditional iteration for j retained samples yields E Tr e^(θ Σ X)<=D exp(j g_n). Markov at average op threshold
    2 g_n/θ + C_2 n/(θ j)
gives probability <=D exp(−j g_n−C_2 n)<=exp(−Ω(n)) for C_2>ln2, since D=2^n. Importantly j may be huge; threshold retains g_n term, so no assumption j g_n small. Since θ∼n, threshold≤exp(−Ω(n))+O(1/j). All constants depend on fixed entropy slack but not p or m. Union L residues (and n sites if needed) tiny. Residue classes retain j>=m/(2L) once m>=4L; restore discarded first L samples norm cost<=4L/m. Conditional expectation of one-fault-bin averaged adjoint op <=exp(−Ω(n))+O(L/m), since norm always≤4 on failure. Thus m≫n suffices (L=O(n)); **no m≫n² requirement**.

## 4. Prefix length negligible at p=o(n^-2)

Choose b=b_n→∞ slowly such that b a/n→0 and n² p b³→0, e.g.
    b=min[(n/a)^(1/2),(n²p)^(-1/6),n^(1/10)].
Take prefix T=ceil(b/(np)), expected fault count ~b, T/t=O(b a/n)→0. Suffix ℓ=t−T has same entropy slack c. Partition prefix into B=ceil(b^4) bins m=floor(T/B) and remainder<B. Then m~1/(n p b³), so m/n→∞. Count K in [1,ceil(2b)] with probability→1, and conditional on this, distinct-full-bin fault pattern with probability1−o(1) via pair collision≤2K²/B, trailing≤KB/T; B/T approximately1/m and b<=n^1/10 keeps trailing loss o(1).

For each good pattern and selected occupied bin, condition on original chosen bin indices, sites, all other fault rows and gate choices outside chosen bin. Selected row uniform inside its bin, independent gates, and other paths unitary outside; adjoint observable before selected bin M' positive≤4I with same normalized trace as M. Section3 smoothing conditional expected op≤o(1) on suffix-good event. Other unitary factors preserve op; convexity over fault patterns, bad mass o(1) cost≤4. Thus E_prefix ||Π† M||op→0 uniformly on suffix-good. Suffix failure probability tiny; take total expectation and square root via Jensen in Uhlmann pointwise half-diamond bound. Actual suffix tail costs o(1) separately under composition, so total actual complete half diamond to Rτ tends0 in expected and in probability. Any-comparator lower for c<ln4 unchanged from prior note Section2 (proper binomial rank, unital output marginal trim). Exact leading t*=ln4/h(p), all independent exact 2-designs including Haar.

## 5. Scope

This is a genuine non-Clifford polynomial weak full-reference result matching spectral Clifford β>2 threshold under binary Pauli faults. It uses explicit conditional Choi smoothing and independent physical noisy prefix; not a generic Choi-distance-to-diamond conversion. No claim for β<=2, general CPTP or Gaussian critical at polynomial weak p. Prior comparisons as in preceding note; historical priority still open. AI-assisted research.
