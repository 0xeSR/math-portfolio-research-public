# K147 extension: every regularly varying index−4 critical variance-boundary law

**Generalization of K147_log_variance_boundary_excursion.md, independently reviewed as part of the stronger arbitrary Gaussian-domain result.** The log-variance boundary proof extends to arbitrary positive slowly varying factor L with divergent integrated tail. This covers all regularly varying critical per-split probabilities q_r~c L(r) r^{-4} for which variance diverges, including log-power, loglog and more rapidly varying slowly-varying factors. Still not arbitrary oscillatory weights outside this regular variation class, noncritical weights, or stable α<2. The source's broad exceptional-law clause remains partial.

Use same critical tandem steps and fixed endpoints as the companion. Assume c>0, L positive eventually locally bounded slowly varying (replace by a measurable asymptotic equivalent as needed), and

    ℓ(x)=1+∫_1^x L(t) dt/t →∞.

Changing L on bounded intervals is harmless. Classical Karamata/Potter theory: ℓ is nondecreasing, slowly varying, L(x)=o(ℓ(x)), and for every η>0, ℓ(y)/ℓ(x)≤C_η(y/x)^η for y≥x≥1 after adjusting finite region. Choose increasing b_N regularly varying of index 1/2 with b_N²~N ℓ(b_N) (asymptotic inverse of regularly varying x²/ℓ(x)); set r_N=N b_N, κ=c/6, M=[[2,−1],[-1,2]], H(s,t)=st(s+t)/(2κ). Slow variation gives b_{⌊Nt⌋}/b_N→√t, r_{⌊Nt⌋}/r_N→t^{3/2}. Eventually all widths positive, g=1; keep g notation to align old K147. Then all three conclusions of companion Theorem hold with this b_N,r_N, covariance κM (not κ/2), and sharp endpoint

    P_N^+(x,y) ~ g h(x)h*(y)/(π√3 κ² r_N² b_N²)
              ~ g h(x)h*(y)/(π√3 κ² N⁴ ℓ(b_N)²).

Here h is the same exact coefficient harmonic function. The original weighted partition function multiplies by λ^{m+n} C(λ)^N as before. L=1 gives b_N~√(N log N/2), hence equivalent to earlier normalization √(N log N) with covariance κ/2.

## 1. Gaussian domain of attraction and free local limit (replacement of companion §2)

Width probabilities (r+1)q_r~c L(r)r^{-3}; Karamata summation gives P(|T|>R)=O(L(R)/R²), E[|T|;|T|>R]=O(L(R)/R), E[|T|³;|T|≤R]=O(R L(R)), and by split sums

    E[TT^T;|T|≤R] ~ κ ℓ(R) M.

The difference between a Euclidean-norm and width cutoff is bounded by C∫_{aR}^{bR} L(t)dt/t=O(L(R))=o(ℓ(R)) for fixed positive a,b, so same limit. Centered triangular-array truncation at b_N has chance of any omitted step O(N L(b_N)/b_N²)=o(1); removed mean in scaled N steps same order; covariance→κM. Lindeberg holds because variance from εb_N to b_N is O_ε(L(b_N)), negligible relative to ℓ(b_N). Hence usual triangular-array functional CLT and maximal-jump convergence.

Characteristic function expansion as before gives 1−φ(θ)~(κ/2)ℓ(1/|θ|) θ^T M θ uniformly in direction: centered Taylor expansion of truncated part, third-moment/tail errors O(|θ|² L(1/|θ|)), lower order. For small θ, |φ(θ)|≤exp(−c_0 |θ|² ℓ(1/|θ|)). Under θ=u/b_N, on |θ|≤δ with δ sufficiently small use Potter for |u|≥1:

    ℓ(b_N/|u|)/ℓ(b_N) ≥ C^{-1}|u|^{-η},

and monotonicity for |u|≤1. Thus φ(u/b_N)^N dominated by exp(−c|u|^{2−η}) for |u|≥1 and by exp(−c|u|²) for |u|≤1, with 0<η<1. Outside small θ-neighborhood on torus exponential bound from g=1 support differences as before. Pointwise limit exp(−u^TκM u/2) and dominated L¹ inversion prove uniform free LLT and sup free transition ≤C/b_k². Adjoint same.

## 2. Infinite-mean renewal and uniform harmonic scaling (replacement of §3)

Exact h recurrence from old K147 and log-boundary companion remains valid because surviving face sums finite (q_r has exponent −4). Renewal coefficients c_i=Σ_{r≥i}(r−i+1)q_r~κ L(i)/i² by Karamata summation (difference of the two tail sums; equivalently integrate scaled x≥1 with Potter domination). Interarrival c_i/p has tail ~κ L(i)/(p i), truncated mean ~κ ℓ(i)/p. Erickson 1970, §2(ii), Eq.(2.4), arithmetic α=1 SRT gives p u_a times truncated mean→1, so

    u_a~1/(κ ℓ(a)),
    U_a~A/(κ ℓ(A)),
    V_a~A²/(2κ ℓ(A)),    A=a+1.

Karamata summation gives last two. All coefficients positive; comparability global. Therefore h(a,b)=(b+1)(V_a+bU_a/2)≍AB(A+B)/ℓ(A). At interior scaling divide by r_N~b_N³/ℓ(b_N) and use slow variation, giving H(s,t). Near boundary, Potter (e.g. exponent η<1) bounds normalized h by C(A/b_N)^{1−η}(B/b_N)((A+B)/b_N) when A≤b_N, and bounded-ratio comparison for b_N≤A≤C b_N. Thus convergence uniform on compact closed quadrant including tangential approaches. h* swapped.

## 3. Sublevel count, survival and killed bounds (replacement of §4)

At threshold δ r_k, 0<δ≤1, set b=b_k. If A≤b, ℓ(A)≤ℓ(b) implies AB(A+B)≤Cδ b³. Count by cubic argument of old K147 (or split A,B≤(δ b³)^{1/3} and sum inverse squares above it), O(δ^{2/3}b²) when both A,B≤b. If A≤b,B>b, count ≤Σ_{B>b} Cδ b³/B²≤Cδ b². If A>b, Potter ℓ(A)/ℓ(b)≤C(A/b)^η, hence B≤Cδ b^{3−η}/A^{2−η}; summing A>b gives Cδ b² for η<1. Thus uniformly

    # {h≤δ r_k} ≤ C δ^{2/3} b_k².

Finite k adjusted. Use this in the same survival half-time recursion: P_x(τ>k)≤h(x)/(δ r_k)+Cδ^{2/3}P_x(τ>⌊k/2⌋); ratio r_k/r_⌊k/2⌋ bounded, choose δ small. Then free middle kernel gives

    P_x(τ>k)≤Ch(x)/r_k,
    P_k^+(x,z)≤Ch(x)/(r_k b_k²),
    P_k^+(x,y)≤Ch(x)h*(y)/(r_k² b_k²).

## 4. Endpoint control (replacement of §5)

The same h increment-ratio inequalities hold: increment in a raises h by at most C B(A+B)/ℓ(A); decrement i≤A/2 uses comparability ℓ(A−i)~ℓ(A) uniformly (or Potter), larger decrement trivial R'≥0≥1−C i/A. Vertical increase ratio bound unchanged C/B(j+j²/(A+B)). For X horizontal, omitting killed X≤−A yields truncated-centering term A E[|X|;X≤−A]=O(L(A))≤Cℓ(A), and truncated variance O(ℓ(A)). Thus

    E^h[A_1²−A²]≤C ℓ(A).

For stopper threshold K≥2 and A,B<K, f_K(B)=min(B,K), same vertical cap proof as before: face j≤K gives width r≤2K and sum ≤C/B Σ r³ q_r≤C ℓ(K)/B. Face j>K gives at most A surviving splits and tail sums Σ_{r>K} r q_r=O(L(K)/K²), Σr² q=O(L(K)/K), hence contribution ≤C L(K)/B≤Cℓ(K)/B. Southeast term C/B; unweighted capped mean≤0 by centering. Therefore E^h[f_K(B_1)−f_K(B)]≤Cℓ(K)/B.

Unlike L=1 case one must NOT bound ℓ(A_k) by ℓ(k) and assume ratio ℓ(k)/ℓ(b_k) bounded; an arbitrary slowly varying L can make that ratio unbounded. Instead use a weighted killed fourth-moment induction. As before truncated fourth-power bound and centering yield M_{k+1}≤M_k+C E[A_k² ℓ(A_k)1_surv], M_k=E[A_k⁴1_surv]. Potter with fixed 0<η<1, b=b_k, gives

    A² ℓ(A) ≤ C ℓ(b)(A²+b^{-η}A^{2+η}).

By Hölder, survival and M_k, with ρ=(2+η)/4<1,

    E[A² ℓ(A)1_surv]
      ≤ C_x ℓ(b)[M_k^{1/2} r_k^{-1/2}
                + b^{-η} M_k^ρ r_k^{-(1−ρ)}].

Inductively assume M_j≤K b_j⁴/r_j for j<k. Then each increment ≤C_x(K^{1/2}+K^ρ) ℓ(b_j) b_j²/r_j. Karamata summation of the regularly varying sequence ℓ(b_j)b_j²/r_j=ℓ(b_j)b_j/j (index −1/2) gives sum O(ℓ(b_k)b_k)~O(b_k⁴/r_k). Choosing K large enough since exponents <1 (adjust finite initial step) proves desired induction M_k≤K b_k⁴/r_k. Cauchy–Schwarz now gives E[A_k²1_surv]≤C_x b_k²/r_k.

For E^h(1/B_k), on B≥b bound1/b. On B<b use directly global

    h(A−1,B−1)/B ≤ C(A²+b²)/ℓ(b).

Indeed for A≥b monotonic ℓ(A)≥ℓ(b) and A+B≤2A. For A≤b Potter ℓ(b)/ℓ(A)≤C(b/A)^η, and A(A+B)≤2Ab, giving ≤C b²/ℓ(b) because η<1. Combining killed second moment and survival gives E^h1/B≤C_x b²/(r_k ℓ(b))≤C_x/b (using b_N²~Nℓ(b_N)). This argument avoids any incorrect assumption that ℓ(√b) comparable to ℓ(b).

Stop at hitting max(A,B)≥K capped k. Horizontal squared drift ≤Cℓ(K), vertical capped at K drift≤Cℓ(K)/B. By ∑_{j≤k} 1/b_j = O(k/b_k) (Karamata, exponent −1/2), Markov at stopped observables yields

    P^h(max_{j≤k} max(A_j,B_j)≥K)
      ≤ C_x[(k+1)ℓ(K)/K² + ℓ(K)(k+1)/(K b_{k+1})].

For k=TN,K=A b_N, first N→∞ then A→∞ proves tightness using slow variation and b_N²~Nℓ(b_N). For k=δN,K=ε b_N, limsup ≤C_x(δ/ε²+√δ/ε), proving endpoint modulus. No untruncated vertical moment was taken.

## 5. Entrance, sharp kernels, excursion and block (unchanged)

Replace γ in log-boundary companion by κ and scales by b_N,r_N above. The harmonic uniformity, sublevel count, survival/killed bounds, free FCLT/LLT and stopped Doob endpoint estimates are exactly the hypotheses used in §6 there. Brownian reflection determinant and H-transform entrance kernel apply with covariance κM and H=st(s+t)/(2κ). Interior Doob limit by nonnegative terminal weights of expectation1 and limit expectation1 (UI), tightness and boundary exclusion by small harmonic-level bound, early endpoint stopping, then Markov+entrance continuity identify full path. Finite entrance measures μ_{N,k}=r_N/h(x) ΣP_k^+(x,z)δ_{z/b_N} converge by separating h≤δr_N (mass O(δ^{2/3})) and dividing away from it. Free bridge LLT and no atom at zero minima give killed interior kernel; split with entrance measures once and twice to give sharp one-end and fixed-endpoint kernels. Exact constants are those written in companion with γ replaced by κ; r_N² b_N²=N² b_N⁴~N⁴ℓ(b_N)². Positive asymptotic yields eventual admissibility. Conditioning density relative to h-transform uniformly bounded on initial fraction and converges on interiors; adjoint final segment gives entire excursion, and iid sublinear block TV follows from same free maximal bound and kernel ratio (b_d/b_N→0). See companion for detailed unchanged passage.

Thus the full regularly varying index−4 variance boundary is settled for fixed endpoints in quadrant, including slowly varying factors that make ℓ grow very differently from a logarithm. This does not assume finite variance or finite transformed vertical mean. Prior stable-map theorem arXiv:2202.02289 (direct PDF checked), explicitly restricts α∈(1,2) and derives infinite-volume law and stable contour, not the finite two-end Gaussian boundary treated here. Classical regular variation and renewal inputs credited; no global priority or principal Lean verification. Independent internal review passed at the stated scope.
