**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Independent mathematical audit PASS. Sufficient coding criterion; actual arbitrary-scattered conditional entropy estimate missing. No complete Lean formalization claimed.

# Uniform random-code theorem from per-pattern smooth conditional min entropy

General strengthening of audited uniform full-record diamond terminal erasure coding. This is an exact sufficient condition, not proof of needed conditional entropy estimates for diverging-depth arbitrary-scattered sets. It removes the need to sum pattern-dependent smoothing errors over exponentially many erasure patterns, using common global spectral clip and double-exponential Gaussian concentration.

Assume any efficient flagged instrument with physical input/output dimension D=d^L (can generalize dimensions), fine Kraus M_y, mixed-input q_y=Tr M†M/D, normalized pure Choi |ψ_y>=vec(M_y)/√(Dq_y) on R0,Q with R0 dimension D. Suppose global output spectrum high cutoff at λ=2^{-aL}, expected bad mass ε_L=o(1); common P_y=1_{Σ_y≤λ}, clipped subnormalized pure vector |ψ_y^g>=(I⊗P_y)|ψ_y>. Its R0 marginal op norm≤λ (same nonzero singular spectrum). Let family of candidate erased sets A have N_L≤exp(poly(L)) (all subsets ≤2^L). Denote actual clipped marginal ω_{y,A}=Tr_{B=Q\A}|ψ_y^g><ψ_y^g| on R0,A.

Suppose for each y,A there exists subnormalized ζ_{y,A}≥0, trace≤1, and normalized η_{y,A} on A such that
ζ_{y,A} ≤ 2^{-bL} I_{R0}⊗η_{y,A},                    (1)
E_{q} max_A ||ω_{y,A}−ζ_{y,A}||₁ = o(1).              (2)
This is a uniform per-record smooth conditional min entropy H_min(R0|A)≥bL sufficient condition (purified-distance smoothing implies trace smoothing). Choices measurable; may use finite-dim compact/approximate dense selection with vanishing slack. There is one deterministic initial code of any strict rate r<min(a,b), common all record-adaptive erasure policies A(y) known to decoder, with diamond error o(1). No need smoothing error ×N_L→0; only expected maximum (2). This is stronger than a naive union over smoothed branch errors, but the actual estimate (2) still required uniformly.

## 1. Gaussian compression and weighted Wick

Choose intermediate rate r<r0<min(a,b), K0=floor2^{r0L}, G D×K0 iid circular complex variance1/D. For operator X on R0,A define positive linear random compression
C_G(X)=(D/K0)(G^T⊗I) X (bar G⊗I)
(matrix transpose orientation from vec(M), immaterial; choose consistent basis).
E C_G(X)=π_{K0}⊗X_A for all X. For Hermitian difference Δ, ||C_G(Δ)||₁≤Tr C_G(|Δ|) by positivity, so E norm≤||Δ||₁. Thus mean trace difference between compressed actual clipped ω and smoothed ζ ≤their trace error.

For fixed y,A set T=(I⊗η^{-1/4}) ζ (I⊗η^{-1/4}) on support of η (pseudoinverse). By (1), T≤2^{-bL} I⊗η^{1/2}; hence Tr T²≤2^{-bL} Tr[T(I⊗η^{1/2})]=2^{-bL}Trζ≤2^{-bL}.
Wick identity for any Hermitian T:
E ||C_G(T)−π_{K0}⊗T_A||₂²=Tr T².
Indeed with standard complex gaussian column z_i=√D g_i, operator-valued (i,j) block is (1/K0) Σ_{u,v} z_{ui} T_{uv} bar z_{vj}; independent Wick contraction for offdiagonal i≠j and centered second pairing for diagonal i=j each yields Tr T²/K0²; sum K0² blocks. Weighted Hölder (Schatten 4,2,4):
||C_G(ζ)−π⊗ζ_A||₁
≤ ||I_{K0}⊗η^{1/4}||_4² ||C_G(T)−π⊗T_A||₂
=√K0 ||...||₂.
Thus expected smoothed decoupling≤√(K0 2^{-bL}) exponentially small, uniformly y,A. Target normalizing trace is s_{y,A}=Trζ≤1.

## 2. Uniform maximum without smoothing-error union

For each y,A choose purification |ζ> on R0,A,E' (may enlarge E'); actual clipped |ψ_y^g> purifies ω on R0,A,B. Their compressed purification vectors after √(D/K0)G^T on R0 are linear Gaussian functions of same G. Each has real covariance op norm ≤λ_*/(2K0), λ_*=max(2^{-aL},2^{-bL}), because actual R0 marginal bounded by λ and ζ_R≤2^{-bL}I by tracing (1); nonzero singular values of purification map match R0 marginal. Expected squared norms≤1.

Radially clip both compressed vectors to Euclidean radius2. On radius2 ball pure-density map has trace-norm Lipschitz constant4, reducing systems by partial trace cannot increase. Thus the unweighted trace-difference function between the two clipped RA densities is O(√(λ_*/K0))-Lipschitz in standard real Gaussian coordinates, even though purifications differ in auxiliary systems; triangle sum of two Lipschitz bounds. Similarly smoothed decoupling trace norm to fixed π⊗ζ_A from clipped purification is Lipschitz of that order. Gaussian centered mgf ≤exp(C λ_* t²/K0). For each f family, E max_A(f_A−Ef_A)≤C√(λ_* log N_L/K0)=o(1). Clipping error expected maximum negligible: vector norms Lipschitz √(λ_*/(2K0)), expectation≤1, tails Pr(norm>2)≤exp(−K0/λ_*), fourth moment≤2; union N_L=exp(poly L) against doubly exponential tail and Cauchy-Schwarz. Thus E_{G,q} max_A ||C_G(ω_{y,A})−π⊗ζ_{y,A;A}||₁=o(1) by (2), expected trace-difference contraction and Wick estimate. Crucially no summation of η_L=E max smoothing error over N_L.

## 3. Uniform diamond as in audited two-stage proof

For actual clipped pure branch after intermediate G, generalized Uhlmann yields isometric decoder on remaining B (finite extra environment) aligning its purification to |Φ_{K0}>⊗purification of ζ_A; squared vector distance ≤the preceding trace error (subnormalized Powers–Størmer). The corresponding PSD input error E_{y,A} has normalized trace ≤that trace error and E_{y,A}≤2F_y+2 s_{y,A}I, F_y=Gram of actual clipped branch (independent A). Ideal Kraus amplitude √s_{y,A}. Good Gram concentration F_y≤2 except doubly-exponentially small event from covariance λ; weighted-exp net and bad expectation as previous theorem. Second independent Haar compression W:K→K0, sphere-net max over A yields integrated common op error o(1), since log N polynomial and K≪K0. This is exactly the uniform diamond-norm proof, now with the smoothed target; actual clipped branch is unchanged by the ◇ smoothing, so bad spectral operator B_bad=∫M†(I−P)M common independent A and compressed op o(1). Final Gaussian GW→isometry polar correction norm o(1). For any adaptive A(y), branch-vector comparison bounded by integrated max PSD error; ideal environment mass ∫q s_{y,A(y)}≥1−ε_L−E max smoothing trace error=1−o(1), so normalize with o(1) cost. CPTP inverse of W gives exact logical ideal. One code all policies, no hidden-output-measurement selection allowed.

## 4. Application prospects and limitation

For fixed finite horizon t, persistent separator graph yields exact tensor product of segment states for every fine record, regardless crossing gate label correlations. Segment lengths O(log L) with high probability for fixed p,t, and actual state ensemble independent conditional masks after marginalizing irrelevant crossing Haar labels. For each arbitrary scattered erasure subset, canonical reference purification factors by segments; conditional von Neumann entropy H(R0|A)=Σ_j[S(σ_{B_j})−S(σ_{A_j})]. Uniform product quantum AEP via sandwiched Rényi near1 (dimension bound log dim segment=O(log L)) can give subnormalized smoothing condition with rate worst such sum/L minus o(1), simultaneously error bound uniform over pattern and record on max-segment event. This would lead to fixed-depth variational knapsack achievable rate (proof of AEP and renewal optimization still to write), not automatically a matching converse since min of coherent informations is not generally concave in input.

For diverging T=oL, persistent cuts vanish beyond logarithmic T. One can coarsen seam controls across blocks b≫T to make mixed-input output product and hidden env dimension d^{oL}; however an adversary selecting erasures from fine omitted labels can violate coarse cylindrical selection. Product block smoothing only yields trace error exp(-c L/b) generally, whereas hidden env dimension grows exp(O(T L/b)), so transferring per-pattern smoothing through arbitrary hidden-label-selected erasure is not automatic. Direct fine-record uniform conditional entropy estimate (2) still missing. Actual stationary horizontal entropy/overlap AEP doesn't determine arbitrary scattered A entropy/correlation profile. No exact scattered law claimed from this criterion.

## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical audit here refers to separately conducted proof review, not external peer review or complete machine formalization.
