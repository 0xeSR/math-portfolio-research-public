# K147: Brownian quadrant excursion at the divergent logarithmic variance boundary

**New scoped theorem, submitted for independent mathematical review.** For critical positive tilt with per-split probabilities q_r~c r^{-4} (c>0), the finite fixed-boundary conditioned bipolar contour has a genuine Brownian quadrant-excursion limit after nonstandard scaling √(N log N), together with a sharp fixed-endpoint killed transition asymptotic of order N^{-4}(log N)^{-2}. This fills a natural infinite-variance critical case beyond the current K147 finite-variance theorem and √N escape bound. The proof extends its renewal-harmonic/Doob-transform argument by truncated stopped-moment estimates, needed because the transformed vertical increment now has infinite mean. No comprehensive exceptional-weight classification or priority claim.

Source: Kenyon–Miller–Sheffield–Wilson arXiv:1511.04068, Remark 1 following the weighted map theorem, asks characterization where criticality/moment assumptions fail. Adjacent primary prior: Gwynne et al., *Bipolar oriented random planar maps with large faces and exotic SLEκ(ρ) processes*, arXiv:2202.02289 treats regularly varying stable index strictly between 1 and 2 and infinite-volume/related explored-domain limits. The present borderline is Gaussian domain of attraction of infinite variance, with finite size, both endpoints fixed and quadrant conditioning; not a restatement of that α<2 result.

## 1. Definitions and precise theorem

Use current K147 notation: steps e=(1,−1) with probability p, and (−i,j) with probability q_r for each split i,j≥0, i+j=r, with p=Σ_r r(r+1)q_r/2 (critical centered tilt), p+Σ_r(r+1)q_r=1. Assume q_r~c/r⁴. This is realized e.g. by a_k proportional to k^{-4} at radius λ=1, adjusted to solve B(1)=1. Because all sufficiently large q_r positive, the step difference lattice has index g=1. We retain g symbol in formulas for comparison with existing K147, but in this specific asymptotic g=1. S is the iid contour walk killed on exiting Q=Z_{≥0}², τ exit time, P_k^+ killed kernel. Fix x=(0,m), y=(n,0) (n here denotes fixed right-boundary integer, not length N), or arbitrary fixed quadrant endpoints. Let

    κ=c/6, γ=κ/2=c/12,
    b_N=√(N log(N+2)), r_N=N b_N,
    M=[[2,−1], [−1,2]].

The notation r_N for harmonic scaling is distinct from face width r. Let H(s,t)=st(s+t)/(2γ). The theorem is:

1. Under conditioning τ>N,S_N=y, the linearly interpolated S_{⌊Nt⌋}/b_N converges in law in uniform topology to the Brownian unit quadrant excursion with covariance γM.
2. For the positive killed harmonic function h below, h*(a,b)=h(b,a), k/N→t>0, and compatible lattice arguments,

    b_N²/g P_k^+(z_N,w_N) → q_t^+(z,w),
    r_N b_N²/(g h*(y)) P_k^+(z_N,y) → e_t(z),
    r_N² b_N²/(g h(x)h*(y)) P_k^+(x,y) → c_t=[π√3 γ² t⁴]^{-1},

where z_N/b_N→z,w_N/b_N→w interior, q_t^+ is killed Gaussian density for covariance γM, and e_t(z)=lim_{w→0} q_t^+(z,w)/H(w). In particular P_N^+(x,y)~g h(x)h*(y)/(π√3 γ² N⁴(log(N+2))²). The corresponding original total weight Z_N=λ^{m+n} C(λ)^N P_N^+ has the same sharp subexponential factor.
3. As in old K147, any block of d=o(N) steps starting in a fixed interior time fraction approaches iid law in TV. This is an optional consequence of the new endpoint limit.

## 2. Free Gaussian limit and lattice local limit at logarithmic scale

Write T for one step. Width r step probability is (r+1)q_r~c r^-3. Thus P(|T|>L)=O(L^-2), E[|T|;|T|>L]=O(L^-1), E[|T|³;|T|≤L]=O(L). Truncate by width rather than Euclidean norm (comparable up to factors); the second moment matrices differ by O(1) if cutoffs differ by any bounded factor. For each width, sum over splits gives Σ i²=r(r+1)(2r+1)/6, Σ i(r−i)=r(r+1)(r−1)/6. Therefore

    E[T T^T; |T|≤L] ~ κ log L M

(componentwise matrix asymptotic). Centering holds by the critical tilt. At b_N, N/b_N²=1/log(N+2) and log b_N/log(N+2)→1/2, so limiting covariance is γM. The truncated triangular array at |T|≤b_N has vanished cumulative scaled mean (O(N/b_N²)), covariance as displayed, and Lindeberg condition because the second moment between εb_N and b_N is O_ε(1) using q_r=O(r^-4). Probability of any removed step in N trials is O(N/b_N²)→0. The usual triangular-array functional CLT therefore yields Brownian limit with vanishing scaled maximal jumps, uniformly interpolated. Equivalently apply scalar Lindeberg to increments and the maximal inequality for truncated centered increments on short intervals to obtain path tightness.

For self-contained free LLT, the characteristic function φ(θ) satisfies, uniformly in direction as θ→0,

    1−φ(θ) = (κ/2) log(1/|θ|) θ^T M θ + o(|θ|² log(1/|θ|)).

Indeed expand at |T|≤1/|θ| using centering; third remainder ≤C|θ|³ O(1/|θ|)=O(|θ|²) and tail errors (including first-moment correction) are O(|θ|²). Hence |φ(θ)|≤exp(−c_0|θ|² log(1/|θ|)) for small θ. Because q_r positive eventually, differences of consecutive support steps generate Z² (difference of two splits gives (1,1), consecutive widths give (0,1) modulo it), so on compact-separated frequencies in [−π,π]² modulus uniformly <1. Fourier inversion after θ=u/b_N gives convergence in L¹ of φ(u/b_N)^N on rescaled torus to exp(−u^TγM u/2): on |u|≤√b_N, log(b_N/|u|)≥.5 log b_N so Gaussian domination; intermediate b_N^-1/2≤|θ|≤δ has exponential bound exp(−cN log b_N/b_N) by the monotonicity of s²log(1/s) at small s; larger frequencies exponential. This proves the uniform lattice LLT and free bound sup P_k(a,b)≤C/b_k² (k≥1). Same for adjoint. For k/N→t, b_k/b_N→√t and r_k/r_N→t^{3/2}.

## 3. Killed harmonic function, infinite-mean renewal

Reuse exactly the coefficient identities in old K147 §Harmonic function. Let

    d_i=Σ_{r≥i}q_r,
    e_i=Σ_{r≥i}(r−i)q_r,
    f_i=Σ_{r≥i}binom(r−i+1,2)q_r,
    c_i=f_{i−1}−f_i=d_i+e_i (i≥1),
    u(z)=1/(p−Σ_{i≥1} c_i z^i),
    U(z)=u(z)/(1−z), V(z)=U(z)/(1−z).

Here c_i is a renewal coefficient, not the constant c from q_r. Criticality gives f_0=p and Σ c_i=p; all f_i finite by decay q_r=O(r^-4), even though F(1)=Σ f_i=∞. All identities used in the harmonic proof are valid as formal coefficients or for |z|<1; evaluation F(1) is unnecessary for them. Coefficient computation proves the identical h(a,b)=(b+1)(V_a+bU_a/2), extended by zero, is harmonic: each surviving face sum converges absolutely at fixed a,b since surviving i≤a and h after face grows quadratically in b+j, so Σ j² q_{i+j}<∞. Positivity from c_1>0 holds unchanged. h* swapped coordinates for adjoint.

By Riemann sum or direct summation,

    c_i = Σ_{r≥i}(r−i+1)q_r ~ κ/i².

Thus positive-integer interarrival distribution c_i/p has span1 and tail ~κ/(p i); its truncated mean ~ (κ/p)log i. Erickson, *Strong renewal theorems with infinite mean*, Trans. AMS 151 (1970), 263–291, §2(ii), Eq.(2.4) gives m(i) times renewal mass→1 in the arithmetic α=1 case (retrieved primary PDF and checked exact formulation). Its renewal coefficients are p u_i. Hence

    u_a ~1/(κ log a),  U_a~(a+1)/(κ log(a+2)),
    V_a~(a+1)²/(2κ log(a+2)).

The last two follow by ordinary summation of slowly varying sequence (split initial εa and remainder, or Karamata). All u_a positive with finite initial values, so comparability holds globally using log(a+2). Set A=a+1,B=b+1, then

    h(a,b) ≍ AB(A+B)/log(A+2),   h(a,b)/r_N → H(s,t)

uniformly when (a,b)/b_N→(s,t) in compact closed quadrant. Interior constant is correct because b_N³/r_N=log(N+2)~2 log b_N and γ=κ/2. For boundary uniformity if A grows but A/b_N→0 split A≥√b_N (log ratio bounded) versus A<√b_N (factor A log N/b_N→0); for B/b_N→0 with A bounded away from zero or both small similarly. Sequential compactness gives uniform assertion.

## 4. Killed survival and sublevel count

For threshold L with nonempty sublevel h≤L, h≥c AB(A+B)/log(A+B+2) ≥ c max(A,B)²/log(2max(A,B)+2). Thus max(A,B)≤C(L+1), and AB(A+B)≤C L log(L+2). The old cubic sublevel counting by A,B≤s and then A>s,B≤s³/A² gives

    # {h≤L} ≤ C (L log(L+2))^{2/3}

(adjust finite small L). At L=δ r_k with 0<δ≤1, this is ≤C δ^{2/3} b_k² since r_k log(k+2)=b_k³ and log(δ r_k+2)≤C log(k+2). Free LLT bound C/b_k² and harmonic identity E_x[h(S_k)1_surv]=h(x) yield by splitting at j=⌊k/2⌋

    P_x(τ>k) ≤ h(x)/(δ r_k)+C δ^{2/3} P_x(τ>j).

Choose δ sufficiently small that C δ^{2/3} sup_{k≥2} r_k/r_⌊k/2⌋<1/2. Induction, adjusting k=1 constant by positive minimum h, proves uniform survival P_x(τ>k)≤C h(x)/r_k. Splitting into two and three comparable pieces exactly as in old K147 gives

    P_k^+(x,z)≤ C h(x)/(r_k b_k²),
    P_k^+(x,y)≤ C h(x)h*(y)/(r_k² b_k²).

No finite variance assumption enters these bounds.

## 5. Doob-transform endpoint control despite infinite vertical mean

Use h-transform P^h (terminal killed density h(S_k)/h(x)). For any one transition let R'=h(new)/h(old), with R'=0 on killing. Constants below independent of state.

Horizontal drift: U,V asymptotic and u_a≤C/log(A+2) imply that a unit increase in a raises h by ≤C B(A+B)/log(A+2), so southeast R'≤1+C/A. For surviving face horizontal decrement i<A, monotonicity in b plus telescoping a-decrements gives R'≥1−C i/A. For i≤A/2 this follows from previous unit estimate uniformly on a−i…a (comparable logs); for i>A/2 trivial by taking C≥2. For X=1 or −i>−A, multiply by squared increment coefficient with sign as in old proof to obtain ((A+X)²−A²)R'≤2AX+C X². Killed X≤−A contribute zero and are omitted. Since E X=0, E[X 1_{X>−A}] = −E[X1_{X≤−A}]≤C/A by marginal tail O(A^-2); truncated second moment ≤C log(A+2). Hence

    E^h[A_1²−A²] ≤ C log(A+2).

For vertical coordinate the *uncapped* drift can diverge. Let L≥2, consider states A,B<L and bounded function f_L(B)=min(B,L). Southeast step has Y=−1 and R'≥1−C/B by monotonic a-increase and relative b-decrease (including B=1 killed). Its contribution Y(R'−1)≤C/B. Killed face contributes nonpositively to Δf_L(R'−1). For surviving face i<A with Y=j≥0, increasing b at fixed a bounds

    R'−1 ≤ (C/B)(j+j²/(A+B)).

Put Δf_L=min(j,L−B)≤min(j,L). For j≤L (then total width r=i+j≤2L), sum over at most min(A,r+1) surviving splits to bound

    Σ Δf_L(R'−1) q_r ≤ (C/B) Σ_{r≤2L} r³ q_r ≤ C log(L+2)/B.

The estimate Σ_surv[j²+j³/(A+B)]≤3r³ from old proof is valid without changes. For j>L (so width r>L), use at most A surviving splits, Δf_L≤L, j≤r:

    Σ Δf_L(R'−1) q_r
      ≤ C L A/B [Σ_{r>L} r q_r + (A+B)^{-1} Σ_{r>L} r²q_r]
      ≤ C/B (A/L+A/(A+B)) ≤ C/B.

Original unweighted mean of Δf_L is ≤E Y=0 (clipping reduces positive increments, negative e unchanged for B<L). Therefore, precisely the bound needed at stopped times,

    E^h[f_L(B_1)−f_L(B)] ≤ C log(L+2)/B    if A,B<L.

To bound E_x^h 1/B_k, revisit killed horizontal fourth moment M_k=E_x[A_k⁴1_surv]. A_k≤A_0+k under all surviving paths. For increments X>−A, (A+X)^4≤A⁴+4A³X+11A²X², valid for −A<X≤1; killed X omitted. Dropping vertical killing first, truncated centering contributes ≤C A² and truncated variance contributes ≤C A² log(A+2). Thus

    M_{k+1}≤ M_k+C_x log(k+2) E_x[A_k²1_surv]
           ≤ M_k+C_x log(k+2) sqrt(M_k)/sqrt(r_k).

For k=0 interpret r_0 or bound separately. Taking square roots and summing yields sqrt(M_k)≤C_x (k+1)^{1/4}(log(k+2))^{3/4}; indeed log k/sqrt(r_k)≍k^{-3/4}(log k)^{3/4}. Hence by survival and Cauchy–Schwarz

    E_x[A_k²1_surv]≤C_x log(k+2)/b_k.

For E_x^h[1/B_k], on B_k≥b_k bound by 1/b_k. On B_k<b_k and A_k≤√b_k, h/B≤C b_k^{3/2}, multiplied by survival/h(x) gives O(log b_k / b_k^{3/2})=O(1/b_k). On B_k<b_k and A_k>√b_k, h/B≤C (A_k²+b_k²)/log b_k; use killed second moment and survival (b_k²/r_k=b_k/k≈log(k+2)/b_k). Thus

    E_x^h[1/B_k] ≤ C_x/b_k

for k≥1, finite k adjusted.

Stop at first hit max(A,B)≥L capped at k. Summing horizontal and capped vertical drifts (stopped time terms bounded by unconditional E^h(1/B_j)) and using Markov gives

    P_x^h(max_{0≤j≤k} max(A_j,B_j)≥L)
      ≤ C_x[(k+1)log(L+2)/L²
           + log(L+2)√((k+1)/log(k+2))/L].

The sum of 1/b_j is O(√(k/log(k+2))) by integral comparison or slowly varying summation. On the hitting event at least one stopped observable A² or f_L(B) is ≥L² or L respectively, hence union bound. For k=TN and L=K b_N, first N→∞ then K→∞ proves tightness at all bounded times. For k=⌊δN⌋ and L=ε b_N it gives limsup O_x(δ/ε²+√δ/ε), tending to zero as δ↓0. This supplies the initial endpoint modulus at the correct nonstandard scale, overcoming the infinite vertical first moment.

## 6. Entrance and two-ended conditioning

The Brownian H-transform is exactly the same as in old K147, now using covariance γM with γ=c/12. Three-gap Brownian reflection determinant gives

    e_t(w)= H(w)/(π√3 γ² t⁴) exp(−|v(w)|²/(2γt)),
    v(w)=(2w_1+w_2,−w_1+w_2,−w_1−2w_2)/3.

The old derivation and entrance continuity apply verbatim since γ>0. For starting sequences scaled by b_N tending to an interior point, use free functional CLT, convergence h/r_N→H, and killed path continuity of Gaussian survival. The nonnegative terminal h-transform density converges jointly and has expectation1, as does the Brownian limit by harmonicity. Uniform integrability follows (nonnegative convergent in law with convergent means); hence convergence of transformed path law on any bounded interval, uniformly in starting sequences in compact interior sets.

For fixed x, at positive scaled time k/N→t, the stopped maximal estimate gives tight position. Probability under h-transform that h(S_k)≤δ r_N is ≤ δ r_N P_x(τ>k)/h(x)≤C_t δ, and by harmonic compact convergence any scaled boundary limit must have vanishing h/r_N. Hence every positive-time limit is interior. Markov property and interior path convergence give tightness on intervals away from zero and identify transitions; stopped early-time bound gives tightness at zero. To identify initial entrance, take t>s>0 and propagate any subsequential position at s by Brownian H-transform, then let s↓0 (positions tend to zero by early-time bound); entrance continuity gives unique law and joint distributions. Thus h-transformed paths converge to Brownian H-transform from origin.

The finite measures

    μ_{N,k}= r_N/h(x) Σ_z P_k^+(x,z) δ_{z/b_N}

converge weakly on closed quadrant to e_t(z)dz for k/N→t>0. On compact interior sets divide transformed position law by h/r_N. Removed mass at h≤δ r_N is O_t(δ^{2/3}) by sublevel volume and killed bound; on other sites division ≤1/δ, so tightness and no boundary mass from transformed law. Send δ↓0.

Interior killed LLT: free LLT and free bridge convergence by the usual remaining-transition ratio on any initial segment strictly before endpoint. Ratios bounded uniformly by free LLT bound and positive interior endpoint density; residual lattice class automatic (g=1). Reversal gives tightness at terminal endpoint. Gaussian bridge survival is continuity event (coordinate minimum has no atom at 0). Thus b_N²/g P_k^+(z_N,w_N)→q_t^+. For one end split in half, use adjoint μ_{N,j} and bounded b_N²/g free kernel of first half, uniform convergence on compact interior sets by interior LLT. Entrance semigroup identity yields r_N b_N²/(g h*(y)) P_k^+(z_N,y)→e_t(z). For two fixed ends split once more, use μ_N and bounded one-end rescaled kernel (killed bound) to obtain ∫ e_{t/2}²=c_t. All constants coincide with old Brownian formulas; scale ratios b_k/b_N, r_k/r_N account for t. Positive limit implies eventual admissibility.

The initial conditioned segment density relative to h-transform is h(x)P_{N-k}^+(S_k,y)/(h(S_k)P_N^+(x,y)). Uniformly bounded by two-ended upper bounds and sharp denominator. At interior S_k/b_N→z and k/N→u, its limit is e_{1-u}(z)/(c_1 H(z)). Thus old density/Markov argument now proves Brownian quadrant excursion limit. Adjoint handles terminal segment and gives full uniform functional convergence; maximum jump also vanishes by tightness with continuous limit.

For d=o(N) interior block, conditional on S_j=z, density relative to d iid steps W is 1_{stay}P_{N-j-d}^+(z+W_d,y)/P_{N-j}^+(z,y). On scaled compact interior starting sites, free CLT implies max displacement o_P(b_N), since b_d/b_N→0 (bounded d trivial). Hence indicator→1 and one-end LLT ratio→1 in probability; mean density1 implies TV→0 by E(1−density)_+. Uniform sequential compact and conditioned excursion convergence mix over starting site. This proves optional block claim.

## Scope and prior facts

A complete analytic theorem for the specified critical q_r~c/r^4 family, using classical arithmetic strong renewal theorem and finite-dimensional Gaussian law/entrance facts plus fresh log-scale estimates. The existing K147 finite variance proof supplies harmonic recurrence and Brownian normalization, explicitly reused. No use of finite-variance cone invariance theorem at infinite variance. Not a proof for arbitrary irregular infinite variance, nor stable index<2, nor noncritical weights; broad source remains partial. No end-to-end Lean claim. Independent review especially of stopped cap drift and killed fourth moment is requested.
