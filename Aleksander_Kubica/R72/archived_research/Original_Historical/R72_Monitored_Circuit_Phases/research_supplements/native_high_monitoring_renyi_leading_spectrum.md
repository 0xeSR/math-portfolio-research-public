# Native spatial high-monitoring Rényi entropy spectrum in every finite local dimension

Written December 24, 2026. This is a separate extension of the audited native high-monitoring all-d theorem /agent_notes/quantum_dec24_native_high_monitoring_exact_leading_rate_326.md and the global finite-D Rényi rank-two family /agent_notes/quantum_dec24_global_haar_exact_renyi_root_spectrum_330.md. All probabilities are actual Born, no replica continuation. Ordinary 1D alternating nearest-neighbor Haar U(d²) matching gates, independent site projective measurement probability p after every layer, all outcomes/gates/masks retained, initial maximally mixed state, fixed finite d≥2. T counts single matching layers. Use natural Rényi entropy logarithms, including α=0 Hartley, α=1 von Neumann, α=∞ min entropy. Let q=1−p and h_(T,α)(p)=lim_(L→∞ even) E S_α(ρ_Q(T))/L (existence for small q follows by the same absolutely bounded component expansion/finite-depth entropy-density argument; see below).

Define λ_(d,0)=1. For 0<α<1 define
λ_(d,α) = d [Γ(d+1−α)Γ(d²)/(Γ(d)Γ(d²+1−α))]
              [Γ(d−1+α)Γ(d²−1)/(Γ(d−1)Γ(d²−1+α))].
For 1≤α≤∞ define λ_(d,α)=d/(d+1). Then with the same B(q)=(1+(81/2)q²)(1+(9/2)q)^4 as the native von Neumann theorem and 0<q≤1/100,

2λ_(d,α) p² ≤ liminf_(T→∞) h_(T,α)(1−q)^(1/T)/q
≤ limsup_(T→∞) h_(T,α)(1−q)^(1/T)/q ≤ 2λ_(d,α) B(q).

Thus the matched outer q↓0 leading coefficient is 2λ_(d,α) for every fixed d and every entropy order 0≤α≤∞. In particular at d=2, as α rises from Hartley zero to one, the coefficient decreases continuously from 2 to 4/3 and stays 4/3 for larger α, including min entropy. For fixed d, strict monotonicity in α∈(0,1) follows from the nondegenerate rank-two Haar compression of a rank-d projection in dimension d². No assertion of fixed-q temporal limit existence, nor area-law/volume-law boundary or positive-phase passive lifetime. Order of limits L→∞, T→∞, then q↓0; fixed d and α.

## 1. Concavity of the rank-two Rényi potential

For 0<α<1, put s=2(1−α) and use g_α from the global proof. For positive a,b,
g_α(a,b)=(ab)^α (a^s−b^s)/(s(a−b))=(ab)^α ∫₀¹ (ta+(1−t)b)^(s−1) dt.
This is symmetric, homogeneous and coordinatewise increasing (the latter proved in the global note). Here we prove its additional concavity, needed between clean native bottlenecks.

Let L_t=ta+(1−t)b. If 0<α≤1/2, the integrand a^α b^α L_t^(s−1) is the weighted geometric mean of three positive linear functions with weights α,α,s−1=1−2α, nonnegative and summing to 1. Weighted geometric mean is jointly concave and increasing, so this integrand is concave. If 1/2≤α<1, s∈(0,1], rewrite the integrand as
(√(ab))^s · (ab/L_t)^(1−s).
The first factor's base is the usual concave geometric mean; the second base is a weighted harmonic mean, concave as in the original g_1 proof (swap t↔1−t if matching the denominator convention). Weighted geometric mean of nonnegative concave functions, increasing in its arguments, is concave. Thus in both regimes integrating gives concavity. Extend continuously to the nonnegative quadrant (the earlier explicit ratio formula gives g_α→0 at rank-one boundary). By symmetric concave spectral lift, g_α is concave on positive 2×2 matrices. Symmetry plus concavity also gives g_α(A)≤Tr A/2, since g_α(uI)=u. This proof uses ordinary matrix spectral concavity, not operator monotonicity.

If a fixed reference pair projection is applied mathematically before an arbitrary intervening efficient instrument on the purifying physical system, the unnormalized projected reference output matrices sum to the preceding projected reference matrix. Hence homogeneity plus concavity of g_α shows their sum of g_α is no larger than the preceding value. This is exactly monotonicity of expected projected-pair potential with full-state actual Born normalization (homogeneity cancels outcome probabilities). The pair stays in a common reference support; no quantum input is supplied after bottom EPRs. The result is valid even if the physical Hilbert dimension grows between clean bottlenecks. At clean gates the exact scalar multiplier for each such pair, from the global proof's rectangular F lemma, is d times c_α(P) with rank-d output projector in ambient D=d². The beta-Gamma formula there is precisely λ_(d,α) above. Also λ_(d,α)≥λ_(d,1)=d/(d+1)≥2/3, since the spherical function g_α has parameter s>0 and is pointwise at least g_1; λ≤1 by Hölder in the effect formula.

## 2. Component upper and lower for 0<α<1

Use the same fixed-mask gauge, active components, top-root allocation and BFS enumeration as in the audited native von Neumann theorem, Sections 3–5. Rényi entropy is additive on tensor products, including the limiting orders; conditional Choi vector after measured-wire gauge yields product component ensembles with their respective actual Born laws. Thus the component entropy average is a sum and there is no independence assumption between different root mask events.

For any active component with T+k random open wires, at least T−1−2k gate layers are clean genuinely unique-width bottlenecks. If some exist, condition on history just before the first clean gate. Reference rank≤d because only one physical d-level input wire crosses that time cut; there are no more bottom EPR inputs. Choose an arbitrary fixed basis of that reference support and pad to d, retaining these same pair projections through every later branch. Let F_α be sum of g_α over fixed reference pairs. Initially F_α≤(d−1)/2 by g_α≤trace/2. Section 1 gives exact mean λ_(d,α) contraction at each clean gate and nonincrease across arbitrary other efficient instruments. The dimension-d arbitrary-fixed-basis Rényi entropy comparison from the global spectrum proof gives S_α≤C_(d,α)F_α uniformly on all possible normalized posterior reference states. Consequently mean entropy per component top root is at most C'_(d,α) λ_(d,α)^(T−1−2k), using trivial o ln d instead if there are no clean gates and o roots. All constants independent of T,L,q for fixed d,α.

The native graph enumeration is unchanged. Extra-edge sum coefficients 4 λ^−4 q² and λ^−2 q are bounded by the qubit von Neumann ones because λ≥2/3. Thus the same B(q) and geometric constant give
h_(L,T,α)≤C_(d,α)[2λ_(d,α) q B(q)]^T
uniformly over finite even L≥4.

For an isolated directed path, the first gate leaves π_d on the retained output. Select one fixed rank-two pair of its reference support; its g_α initially equals 1/d. Every later path gate multiplies the actual mean projected pair potential exactly by λ_(d,α). The entropy lower by a single projected pair, proved by concavity of S_α under a two-outcome reference projector in the global note, yields mean path entropy ≥c_(d,α) λ_(d,α)^(T−1). The top-root mask count has 2^(T−1) disjoint isolated path events, each probability at least q^T p^(2T), with no independence asserted across distinct roots. Hence
h_(L,T,α)≥c'_(d,α)[2λ_(d,α) q p²]^T.
This proves the desired liminf/limsup bounds for every 0<α<1, with true actual outcome probabilities and no postselection.

## 3. Orders α≥1, including min entropy

The upper is immediate by Rényi order monotonicity S_α≤S_1 and the independently audited native all-d von Neumann component bound.

For lower it suffices to count the same isolated paths. Their conditional final rank is at most d. Let ε=1−λ_max be the final conditional smaller-eigenvalue mass along an isolated path. The audited von Neumann path estimate gives E S_1≥c_d λ_(d,1)^(T−1). For every δ∈(0,1), S_1≤h(ε)+ε ln(d−1)≤C_(d,δ) ε^(1−δ), where h binary entropy in nats. Jensen yields
E ε ≥c_(d,δ) λ_(d,1)^((T−1)/(1−δ)).
This is exactly the near-purity squeeze used for global higher-order root. Because S_α≥S_∞=−ln(1−ε)≥ε, each isolated path gives the same entropy lower. Multiply by 2^(T−1) q^T p^(2T) to obtain, for every δ∈(0,1),
h_(L,T,α)≥c'_(d,δ)[2 q p² λ_(d,1)^(1/(1−δ))]^T.
The constants are finite and independent of L,T,q,α≥1 for each fixed d,δ. Taking L→∞ then T temporal root liminf, and only then δ↓0, gives ≥2 q p² λ_(d,1). This proves the announced inequalities. We do not claim a constant-factor lower with bare λ_(d,1)^T for α>1, nor any exact finite-time equality of mean Rényi entropies.

## 4. Hartley order zero and thermodynamic first limit

Hartley entropy ln rank is additive on tensor products and bounded above per active component by o ln d. The same active graph count with λ=1 (no clean contraction) yields upper C_d [2 q B(q)]^T, since its extra-edge coefficients are even smaller than the von Neumann qubit ones. For an isolated directed path, each d×d Kraus block from fresh Haar U(d²) is invertible almost surely (determinant is a nonzero real-analytic function of Haar U, or Gaussian frame), and first surviving state is π_d. Thus rank remains d on every positive-probability path branch, except null events. Mean entropy is ln d, giving lower c_d[2 q p²]^T. This proves λ_(d,0)=1 without assuming entropy continuity at α=0.

For any fixed T and q≤1/100, local thermodynamic limit of component entropy per root exists: each finite rooted component shape and its component Haar Born ensemble have identical law in a sufficiently large ring and the infinite spatial line. To dominate the tail uniformly in L, count all components rooted at a given top leaf with m≥1 open edges by BFS in at most binom(4m,m−1)≤2^(4m) encodings (first root leaf fixed, include its gate; any fixed path seed is not needed). Each occurrence has probability≤q^m, and entropy divided by its o roots≤ln d. Thus total probability contribution of size≥M bounded by ln d Σ_(m≥M) (16q)^m, which tends to zero uniformly. This includes Hartley without a continuity assumption. The finite component expectation is determined by its shape as in the measured-wire gauge proof and translation by two identifies root types. Consequently h_(T,α) exists at each fixed T, and all finite-ring bounds pass to it before temporal limits. Taking q↓0 last yields exact leading coefficient for all orders. No fixed-q temporal exponent claim, even though a separate renewal analysis is under investigation.

## 5. Priority scope

Primary prior global and scaling references are those credited in the independent global spectrum note: Bulchandani–Sondhi–Chalker arXiv:2312.09216v2 explicitly excludes Born-weighted Rényi averages; De Luca–Liu–Nahum–Zhou arXiv:2312.17744 and Gerbino–Kim–Giachetti–De Luca–Turkeshi arXiv:2603.10751 study Born and forced universal scaling limits with large dimension/time. The native Haar percolation/Hartley framework follows Skinner–Ruhman–Nahum arXiv:1808.05953 and Gullans–Huse arXiv:1905.05195, who are credited. The new candidate is the all-entropy-order finite-d native high-monitoring leading coefficient spectrum under actual Born weights, with explicit graph expansion bounds and no phase-transition/location or low-monitoring lifetime result. Historical priority remains unconfirmed. The elementary rank-two spherical family and geometric/harmonic mean concavity are established mathematics.
