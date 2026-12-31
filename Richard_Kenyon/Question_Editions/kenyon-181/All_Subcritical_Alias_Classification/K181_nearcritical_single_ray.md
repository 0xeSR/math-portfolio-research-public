# K181: near-critical order-zero alias classification for arbitrary polynomial denominators

**New scope.** Extend Appendix F of the existing K181 corrected paper from uniformly subcritical A≤Amax<1 to A approaching one at any polynomial rate n^(−a), 0≤a<1/3, without imposing h→0 and permitting all polynomial q and arbitrary detuning. The classification is necessary and sufficient for the order-zero normalized error. The actual source asks all orders and all parameter trajectories; this is not the full question.

Use the original paper's notation: m/n and b∈(0,1) stay in fixed compact positive ranges, beta=nb/(m(1−b)), epsilon=2π²nb/[m²(1−b)²], h=sqrt(q³ epsilon), alpha=π sqrt(q/epsilon)(beta−p/q), gcd(p,q)=1, eta=(−1)^(tau q+sigma p). Write S_0=h log|Z_sigma,tau| and I_0=∫ log|1−eta A^q exp(−x²+2i alpha x)| dx, as in K181 Appendix F.

**Theorem.** Fix C<∞ and 0≤a<1/3. Suppose q≤n^C and 0<A≤1−c n^(−a) for fixed c>0; p/q arbitrary reduced positive rational. Set M=ceil(K n^a log n), K sufficiently large depending on c,C. Search for reduced r/s, 1≤s≤M, such that

    |beta−r/s| ≤ D sqrt(log n/(n s))                         (1)

with D sufficiently large fixed (depending on compact bounds,C,a). There is at most one such ray for all sufficiently large n. If none exists or it equals the chosen p/q, set W=0. Otherwise let

    alpha_s=π sqrt(s/epsilon)(beta−r/s),
    W=(q/s)^(3/2) A^s exp(−alpha_s²).

Then S_0−I_0→0 if and only if W→0. The criterion holds for switching sequences. Choice of any sufficiently large K,D does not affect whether W→0. There is no bound on h and this includes q well beyond n^(1/3). The activity gap excludes A=1 and does not cover supercritical activity.

## Proof

The exact expansion from K181 Appendix F follows directly by writing each product factor as a convergent logarithmic series: put X_j=sum of nj independent geometric(b) variables supported on {0,1,...}; then

    S_0=−h m ∑_{j≥1} (−1)^(tau j) (A^j/j)
                        ∑_{v≥0}(−1)^(sigma v) P(X_j=mv) + o(1).     (2)

The independent-of-c source prefactor contributes exponentially small o(1), since q polynomial. Here hm=Θ(q^(3/2) sqrt(n)). The j>M tail in (2) is absolutely negligible uniformly: ∑_v P(X_j=mv)≤1, A^j≤exp(−cj n^(−a)), and ∑_{j>M} A^j/j≤ n^a exp(−cM n^(−a))/c, so choose K to overcome every displayed polynomial.

For each j≤M set N=nj, μ_j=Nb/(1−b), σ_j²=Nb/(1−b)², and retain |mv−μ_j|≤√(H log n) σ_j. Geometric mgfs analytic in a fixed neighborhood uniformly in b yield negative-binomial Chernoff tail ≤2 n^(−c0 H) for all such j, by quadratic centered log-mgf since √(log n)/√N=o(1). Multiplying the total omitted congruence probability by hm∑_{j≤M}1/j makes it o(1) with H large. The corresponding Gaussian tails have uniformly summable lattice envelope: standardized grid spacing m/σ_j=Θ(√(n/j)) tends to infinity uniformly j≤M. Reserve half the Gaussian exponent outside the retained interval and bound the remaining Gaussian sum by a universal constant. Its total prefactor cost is polynomial, so again o(1).

The uniform relative local limit follows from the exact negative binomial mass
    P(X_j=x)=binom(N+x−1,x)(1−b)^N b^x.
For |x−μ_j|≤√(H log n) σ_j, Stirling expansions and the third derivative O(N^−2) of the logarithmic entropy yield

    P(X_j=x)=[1+O((log n)^(3/2)/√n)] exp(−(x−μ_j)²/(2σ_j²))/(√(2π)σ_j).  (3)

Indeed the relative shift in x/N is O(√(log n/N)), the prefactor variation is of this order, and the cubic entropy remainder O((log n)^(3/2)/√N); N≥n. This works uniformly for polynomial j; there is no reliance on logarithmic j. Substitution gives exact coefficients

    (mv−μ_j)²/(2σ_j²)=π²(v−j beta)²/(j epsilon),
    hm/(√(2π)σ_j)=√π q^(3/2) j^−1/2.

Every retained pair (j,v) reduces to a rational r/s satisfying (1), since the standardized tolerance implies |beta−v/j|≤D sqrt(log n/(nj)) and s≤j. To prove uniqueness, if r/s ≠ r'/s' both satisfy (1), the Farey separation gives

    1 ≤ |r s'−r' s|
      ≤ D sqrt(log n/n)(s'√s + s√s')
      ≤ 2D sqrt(log n/n) M^(3/2)→0,

because 3a/2−1/2<0. Thus all retained terms lie on a single ray (j,v)=(s u,r u), u≥1. If (1) locates a ray but no retained pair, its terms were all in the negligible Gaussian tail. If no ray exists, S_0=o(1).

On the unique ray we may restore all omitted u with j≤M at the previously bounded Gaussian tail cost, and all j>M by the exponential activity cutoff, since the prefactor q^(3/2) is polynomial and ∑u^−3/2<∞. Therefore, defining δ_n=O((log n)^(3/2)/√n),

    S_0=(q/s)^(3/2) J(A^s exp(−alpha_s²),eta_s)
          + O(δ_n (q/s)^(3/2) A^s exp(−alpha_s²)) + o(1),       (4)
    J(U,e)=−√π ∑_{u≥1}(e U)^u u^−3/2, eta_s=(−1)^(tau s+sigma r).

The absolute sum in J is ≤√π ζ(3/2)U for U∈(0,1]. If e=+1 the magnitude is ≥√π U. If e=−1 the alternating terms decrease and ≥√π(U−U²/2^(3/2))≥√π(1−2^−3/2)U. These uniform constants hold even as A→1; this is the key order-zero gain beyond the uniformly subcritical Appendix F.

For any selected p/q the target integral is exactly J(A^q exp(−alpha²),eta); absolute convergence follows from A<1. If the ray equals p/q then q=s, its amplitude ≤1 and (4) is additive o(1). If the ray is absent or differs, the target vanishes: q>M entails A^q≤exp(−c M n^−a)→0; if q≤M, failure of (1) for the selected rational entails alpha²≥c1 D² log n (since epsilon=Θ(1/n)). Equation (4) now gives S_0−I_0→0 iff W→0, by the uniform upper and lower bounds on J and δ_n→0. This applies along arbitrary mixtures of cases.

Any change of sufficiently large K,D does not alter the asymptotic criterion: newly included rays with s exceeding the smaller cutoff have amplitude ≤n^(3C/2) exp(−c K log n), and newly included rays whose error exceeds the smaller tolerance have first Gaussian exponential ≤n^(−c1 D²); both →0 with sufficiently large constants. This completes the proof.

## Relation to higher derivatives

This extension is deliberately order zero. For derivatives ℓ≥1 the absolute signed-ray series involves u^(ℓ−3/2), which can diverge as A→1. For a selected unique ray, it is bounded by C_ℓ(1−A)^−(ℓ−1/2), and the relative local error in (3) is additive o(1) when a(ℓ−1/2)<1/2. Other rays require weighted derivative error conditions; do not infer the all-orders equivalence of the uniformly subcritical theorem. For gaps at or beyond n^−1/3, the uniqueness inequality can fail, multiple rational rays appear, and signed cancellation remains a real obstacle.

**Verification:** written probabilistic and analytic proof, not principal Lean verified. Attribution: exact negative-binomial transform and relative local approximation from existing Appendix F, and Kenyon–Wilson original source. Novelty is the near-critical polynomial activity extension via weighted Farey uniqueness and uniform order-zero summability, subject to independent review.
