# K147: all centered Gaussian-domain-of-attraction tandem laws, including irregular infinite variance

**Independently reviewed strongest written Gaussian-boundary theorem.** Remove all regular variation assumptions on individual q_r from K147_log_variance_boundary_excursion.md and K147_regular_variation_variance_boundary.md. The renewal input needed is available in primary Uchiyama arithmetic relative-stability result, not restricted to regularly varying renewal tail. The contour scaling and sharp fixed-endpoint killed kernels extend to every critical tandem increment law in the (nondegenerate) ordinary Gaussian domain of attraction, including arbitrary irregular infinite variance in that domain. This covers the entire Gaussian variance boundary; it does not resolve non-Gaussian stable/irregular domains or noncritical drift.

## 1. Exact theorem and identifying the full Gaussian domain

Use the centered probabilities from current K147: p for e=(1,−1), q_r for each face split (−i,j), i+j=r, p=Σ r(r+1)q_r/2>0. Let

    ℓ(x)=1+ Σ_{r≤x} binom(r+2,3) q_r.

Assume ℓ(x)→∞ and slowly varying. No pointwise upper/lower RV condition on q_r, and zero probabilities at arbitrarily many widths are allowed. Let b_N be regularly varying of index 1/2 with b_N²~N ℓ(b_N), r_N=N b_N. Let M=[[2,−1],[-1,2]], H(s,t)=st(s+t)/2. Then for fixed quadrant endpoints x,y and along the compatible lattice coset (index g of step differences as in old K147),

* the conditioned interpolated path S_{⌊Nt⌋}/b_N given τ>N,S_N=y converges in law uniformly to the unit Brownian quadrant excursion with covariance M;
* killed local limits as k/N→t>0 are

      (b_N²/g) P_k^+(z_N,w_N) → q_t^+(z,w)
      (r_N b_N²/(g h*(y))) P_k^+(z_N,y) → e_t(z)
      (r_N² b_N²/(g h(x)h*(y))) P_k^+(x,y) → 1/(π√3 t⁴),

  where z_N/b_N,w_N/b_N→z,w interior in first two formulas and h,h* exact harmonic functions below. In particular P_N^+(x,y)~g h(x)h*(y)/(π√3 N⁴ ℓ(b_N)²). Original partition weight is λ^{m+n} C(λ)^N times this killed probability.
* the same iid TV approximation for any d=o(N) interior block follows as in the previous boundary proofs.

The slow variation condition is precisely the infinite-variance Gaussian-normal-domain condition here. To see it, the radial norm of a width r step lies between r/√2 and r, and total trace of second moments over widths≤R equals 4ℓ(R)+O(1) because the width sums of i²+j² differ from 4 binom(r+2,3) by a constant multiple of r(r+1), summable by criticality. Thus the radial truncated second moment V(R)=E[|T|²;|T|≤R] obeys V(R/√2)≤4ℓ(R)+O(1)≤V(R)+O(1). If V is slowly varying divergent (necessary for a nondegenerate centered Gaussian domain of attraction by the usual multivariate normal domain criterion, or scalar projections and summation), then squeeze gives ℓ(R)~V(R)/4. Conversely under slowly varying ℓ the characteristic/FCLT proof below directly proves nondegenerate Gaussian domain.

Finite variance critical law already established in current K147, with √N and finite covariance; together they cover the entire normal domain of attraction.

## 2. All tail estimates without regularly varying q_r

View dℓ as positive atomic measure with atom binom(r+2,3)q_r at r, r≥1. For each a,s>0, standard Stieltjes integration by parts and Karamata for the slowly varying monotone ℓ give

    ∫_{(R,∞)} t^{−s} dℓ(t) = o(R^{−s}ℓ(R)),
    ∫_{[1,R]} t^a dℓ(t) = o(R^aℓ(R)).

Indeed the first equals −R^{-s}ℓ(R)+s∫_R^∞ t^{-s−1}ℓ(t)dt, whose two terms cancel at leading order; boundary at infinity zero by Potter. Second equals R^aℓ(R)−a∫_1^R t^{a−1}ℓ(t)dt+O(1), again cancellation. Thus

    P(|T|>R)=o(ℓ(R)/R²),
    E[|T|;|T|>R]=o(ℓ(R)/R),
    E[|T|³;|T|≤R]=o(Rℓ(R)).

For upper bounds uniform finite R adjust positive constants; norm/width comparison changes R by bounded factors, harmless by slow variation. Truncated covariance per width directly equals ℓ(R)M+O(1) by exact split identities (the difference is finite first-width moment); replacing width cutoff by norm changes covariance by O(ℓ(√2R)−ℓ(R))=o(ℓ(R)). Hence E[TT^T;|T|≤R]~ℓ(R) M.

Gaussian FCLT now follows from truncation at b_N exactly as companion: probability of omitted step among N=o(1), scaled mean correction=o(1), Lindeberg from ℓ(b_N)−ℓ(ε b_N)=o(ℓ(b_N)), limiting covariance M. For free LLT, characteristic expansion

    1−φ(θ) = (1/2)ℓ(1/|θ|) θ^T M θ + o(|θ|²ℓ(1/|θ|))

uniform directions uses tail and third-truncated moment estimates just proved. Thus modulus bound exp(−c|θ|²ℓ(1/|θ|)) for small θ, and after scaling Potter gives exp(−c|u|^{2−η}) domination for |u|≥1 near each periodic frequency (η<1). Difference-lattice handling without full support: the support is in e+Λ with Λ full rank, index g by old K147 arithmetic. The modulus-one frequencies are exactly annihilator of Λ on the torus (g points); each translates the above central expansion, with linear phase matching the target if in the compatible coset. On the complement of their fixed neighborhoods modulus uniformly <1. Fourier inversion per neighborhood gives g times Gaussian density on compatible coset, zero elsewhere; uniform LLT and sup free transition C/b_k². Equivalently choose integer basis of Λ and apply aperiodic inversion to T−e in those coordinates. Adjoint same.

## 3. Relative-stability arithmetic renewal theorem unlocks irregular probabilities

Use exact old K147 coefficients d_i,e_i,f_i,c_i,u,U,V as already defined in the two companion proofs. All sums for harmonicity valid since ∑r² q_r finite by centering (and fixed a surviving i bounded), independent of variance. The old exact coefficient calculation yields h(a,b)=B(V_a+b U_a/2), A=a+1,B=b+1, killed harmonic, and swapped h*. Positive span-one interarrival c_i/p has tail

    P[J>i]=f_i/p

by telescoping c_{i+1}+c_{i+2}+…=f_i. Therefore its truncated mean m_J(n)=∑_{i=0}^{n−1} f_i/p. Summing f_i by width,

    p m_J(n)= Σ_r q_r Σ_{i=0}^{min(n−1,r)} binom(r−i+1,2).

For r<n the inner sum is exactly binom(r+2,3) by the hockey-stick identity. For r≥n it is ≤C n r², and nΣ_{r≥n} r²q_r=o(ℓ(n)) by the s=1 tail estimate of §2 (r=n atom included is also o(ℓ(n)) by slow variation). Thus m_J(n)~ℓ(n)/p, slowly varying divergent. We do NOT assume the interarrival tail itself regularly varying.

Primary result: K. Uchiyama, *A renewal theorem for relatively stable variables*, arXiv:1911.10889 / Bull. London Math. Soc. DOI 10.1112/blms.12393, Corollary2 plus explicit arithmetic paragraph; it cites author's exact arithmetic proof in *Estimates of Potential functions of random walks on Z with zero mean and infinite variance and their applications*, arXiv:1802.09832, §9 Appendix(B), **Lemma67**. Retrieved both actual PDFs and checked lemma: for aperiodic nonnegative integer increments T1 and slowly varying L(t)=∫_0^t P(T1>s)ds, renewal mass u_x~1/L(x). This removes Erickson's additional pointwise tail RV condition. Here interarrival c_i/p positive support including1 so span1, m_J slowly varying as proved. Its renewal mass is p u_a in current notation. Hence

    u_a ~1/ℓ(a), U_a~A/ℓ(A), V_a~A²/(2ℓ(A)).

The equality h/r_N→H on scaled compact closed quadrant, including near axes, and global h≍AB(A+B)/ℓ(A) follow exactly by Potter and Karamata as in general RV companion. No pointwise q_r regularity needed. This supplies the increment-ratio bounds (including u_a upper bound) essential for endpoint tightness.

## 4. Survival and endpoint control without any additional tail regularity

The proof in K147_regular_variation_variance_boundary.md §§3–4 uses only the nondecreasing slowly varying denominator ℓ, free bound and tail/truncated moments above. Re-check the few places where RV of individual q_r had been used:

* Sublevel count: on A≤b use ℓ(A)≤ℓ(b), AB(A+B)≤Cδb³; A≤b,B>b yields sum O(δb²) via inverse squares; A>b use Potter to bound B≤Cδb^{3−η}/A^{2−η}, summable η<1; total O(δ^{2/3}b²). No q_r tail assumption. Therefore survival inductive bound Ch(x)/r_k and killed bounds Ch(x)/(r_k b_k²), Ch(x)h*(y)/(r_k² b_k²) unchanged.
* Horizontal transformed drift: omitted large negative increments (killed) contribute only through truncated centering A E[|X|;X≤−A]=o(ℓ(A)); truncated variance O(ℓ(A)); hence drift ≤Cℓ(A). h increment-ratio bounds use u_a≤C/ℓ(A) as now established, and Potter for i≤A/2.
* Vertical cap f_K(B)=min(B,K) when A,B<K: j≤K implies width r≤2K and split sum ≤C/B Σ_{r≤2K} r³q_r≤Cℓ(K)/B. For j>K, at most A surviving splits, cap K gives CKA/B[Σ_{r>K}r q_r +(A+B)^−1 Σ_{r>K}r²q_r] ≤ Cℓ(K)/B by the s=1,2 tail estimates above (indeed lower order). Unweighted capped mean≤0 by centering. Thus E^h[f_K(B_1)−f_K(B)]≤Cℓ(K)/B (no uncapped vertical first moment assumed).
* Killed fourth moment: truncated centering and variance yield M_{k+1}≤M_k+C E[A_k² ℓ(A_k)1_surv]. Potter, Hölder and survival yield inductive drift bound with M_j≤K_0 b_j⁴/r_j, exponent ρ=(2+η)/4<1 and coefficient K_0^ρ (plus K_0^1/2), sum of ℓ(b_j)b_j²/r_j=ℓ(b_j)b_j/j regularly varying index−1/2 of order ℓ(b_k)b_k. Thus M_k≤C b_k⁴/r_k and killed second moment≤C b_k²/r_k. This proof does not use ℓ(k)/ℓ(b_k) bounded. Potter yields global h/B≤C(A²+b²)/ℓ(b) when B≤b, so E^h1/B_k≤C/b_k.
* Stopped observables A² and f_K(B) yield probability bound C_x[(k+1)ℓ(K)/K²+ℓ(K)(k+1)/(K b_{k+1})]. With k=δN,K=εb_N, limsup≤C_x(δ/ε²+√δ/ε), giving vanishing initial modulus. With k=TN,K=Ab_N yields tightness. All constants valid for any L slowly varying in integrated sense defined here.

Thus all required endpoint/entrance estimates survive genuinely irregular q_r, not just their regular variation subclass.

## 5. Conditioned excursion and sharp local kernels

All convergence steps in companion §6 now apply with covariance M and b_N,r_N here: exact harmonic compact scaling, free FCLT/LLT, survival, sublevel and stopped-modulus bounds, plus Gaussian H-transform entrance calculation from old K147. Briefly interior Doob-transform density converges with expectation1 to Brownian harmonic density; positive-time positions tight and away from boundary via small h bound; early path modulus identifies full origin entrance. Finite measures r_N/h(x)Σ P_k^+(x,z)δ_{z/b_N} converge to e_t dz by dividing transformed position law away from h≤δr_N and low-h mass O(δ^{2/3}). Free bridge LLT with Gaussian survival continuity yields interior killed LLT; half-time decomposition with entrance measures yields one-end and then two-fixed-end LLTs, all compatible cosets (intermediate cosets automatic). Sharp two-ended denominator and uniform upper kernel give bounded initial-segment conditional density relative to h transform, limiting e_{1-u}(z)/(c_1 H(z)); adjoint controls terminal segment. Exact reflection normalization c_t=1/(π√3 t⁴) because covariance coefficient now γ=1. Uniform path convergence and optional sublinear-block TV follow as before.

## Scope

This is a complete finite fixed-boundary Brownian excursion theorem for every centered tandem increment law in Gaussian domain of attraction, even irregular and infinite variance. It strengthens prior √N escape statement by identifying exact nonstandard Gaussian-scale limits and endpoint constants, not merely qualitative divergence. Source broadly asks exceptional-weight classification, still open for non-Gaussian attraction/irregular no-attraction or noncritical drift. Existing finite-radius local graph law and zero-radius giant profiles remain separate. Classical Uchiyama renewal input and Gaussian/Karamata machinery credited; no global novelty or end-to-end Lean assertion. Independent internal review of the arbitrary integrated-tail extension passed.
