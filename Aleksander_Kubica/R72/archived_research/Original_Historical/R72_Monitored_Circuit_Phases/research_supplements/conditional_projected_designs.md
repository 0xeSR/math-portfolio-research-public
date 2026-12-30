# Born-conditioned projected ensembles become Haar designs under spectral high-entropy AEP

Sai Suhas Rangineeni, December 24, 2026. Supporting native monitored-circuit theorem, written mathematical proof; independent audit requested. No full Lean verification, external historical priority, or exponential passive phase closure. Disclosure: Developed with AI assistance.

## 1. General instrument theorem

Let an efficient quantum instrument on a D-dimensional input have actual branch Kraus maps M_y from the input to a finite-dimensional quantum output Q_y (one Kraus map per fine record y), with ∫ M_y† M_y dμ(y)=I_D. For continuous records, the base measure μ can include independent controls and counting over outcomes. Set p_y=Tr(M_y† M_y)/D, σ_y=M_y† M_y/(D p_y) when p_y>0. Thus p_y dμ(y) is a probability law and ∫ p_y σ_y dμ=I_D/D. Ignore zero-probability records.

For each y choose a finite rank-one POVM {|v_{y,z}><v_{y,z}|}_z on Q_y, summing to identity, measurably in y and INDEPENDENT OF the random initial encoder. In particular this may be the terminal computational-basis measurement on all physical sites, including the previously measured sites. It may depend on the visible trajectory record, but not on the randomly selected encoding isometry. Define

w_{y,z}=M_y† v_{y,z}/sqrt(D p_y).

The frame identity is Σ_z |w_{y,z}><w_{y,z}|=σ_y. Let P_y be the spectral projection of σ_y onto eigenvalues ≤λ, including zero, for any λ>0. Assume mean discarded spectral mass ε=∫ p_y Tr[(I−P_y)σ_y]dμ. This is spectral mass, not a rank or Rényi-2 condition.

Choose a Haar isometry V:C^K→C^D (1≤K≤D), independently of the instrument, and encode half of a maximally entangled K-dimensional reference. Under record y and terminal outcome z, the normalized pure conditional reference ket is the complex conjugate of V† w_{y,z}/||V† w_{y,z}|| in the chosen maximally entangled basis. Let

u_{V,y,z}=√(D/K) V† w_{y,z},
t_{V,y}=Σ_z ||u_{V,y,z}||²=(D/K)Tr(V†σ_y V).

The actual encoded Born law of y is p_y t_{V,y} dμ(y); conditional on y, terminal outcome z has probability ||u_{V,y,z}||²/t_{V,y}. Define the order-m projected ensemble moment T_{V,y}^{(m)} as the average of the m-fold pure-state density-matrix tensor powers of these reference kets, with these actual conditional probabilities. Let Ω_{K,m}=Π_sym/binom(K+m−1,m) be the Haar pure-state mth moment on the symmetric subspace of (C^K)^⊗m. For every positive integer m, write N=binom(K+m−1,m). Then

E_V E_{y drawn from encoded Born law} ||T_{V,y}^{(m)}−Ω_{K,m}||_1
 ≤ 4(m+1)[√(N λ)+2√ε+2√(K/D)].

(The displayed bound is conservative; constants unoptimized.) This is a conditional design bound in mean trace norm, not just Haar after averaging the trajectory ensemble. Markov's inequality yields a typical-encoder and typical-Born-trajectory statement whenever the RHS tends to zero. The encoder can be selected deterministically with mean design distance no greater than RHS. A common encoder for finitely many predetermined terminal POVM rules or finitely many design orders follows by summing bounds. In particular choosing the largest m already controls every smaller order by partial trace. No simultaneous uniformity over POVMs that depend on V is asserted.

## 2. Homogeneous moment map and clip estimate

We can omit reference complex conjugation in all computations: transpose preserves trace norm and Ω is invariant under transpose.

For u∈C^K, define f_m(u)=||u||² (|u><u|/||u||²)^⊗m, with f_m(0)=0. This positive operator has trace ||u||² and symmetric support. Equip the real vector space C^K with Euclidean norm, and the target Hermitian matrices with Hilbert-Schmidt (HS) norm. For real direction h and u≠0, the derivative of ||u||² has absolute value at most 2||u||||h||. The normalized rank-one projection π_u has derivative trace norm at most 2||h||/||u||: writing û=u/||u||, its nontrivial derivative is |h_perp><û|/||u|| plus adjoint, where h_perp=(I−π_u)h, while the imaginary phase component cancels. Its HS norm is no larger. The derivative of π_u^⊗m has trace norm at most m times that bound because each other factor has trace norm 1. Hence

||Df_m(u)[h]||_1 ≤ C_m ||u||||h||,   C_m=2(m+1).

The same HS bound holds; f_m is differentiable at zero with derivative zero (norm O(||u||²)). Consequently the derivative as real-linear operator into HS matrices satisfies squared HS norm at most 2K C_m²||u||² (sum over 2K orthonormal real directions), and by integrating on line segment

||f_m(u)−f_m(v)||_1 ≤ C_m (||u||+||v||)||u−v||.

For any collection of vectors u_z,v_z, sum this last bound and apply Cauchy-Schwarz. In particular in an expectation/integral with any probability law, if expected summed norms squared of each collection are ≤1 and the expected squared differences sum is ≤η, then expected ||Σ_z f_m(u_z)−Σ_z f_m(v_z)||_1 ≤2C_m√η. This comparison does not require fixing normalized directions, and is valid for zero vectors.

## 3. Gaussian variance calculation

Let G be D×K with independent complex circular Gaussian entries mean zero and E|G_{ij}|²=1/K, so the real and imaginary coordinates independently have variance 1/(2K). For fixed y let w_z^g=P_y w_{y,z}; its frame σ_y^g=P_y σ_y P_y has operator norm ≤λ and trace s_y≤1. Define u_z^g=G† w_z^g, F_y^g(G)=Σ_z f_m(u_z^g). Each individual u_z^g is isotropic complex Gaussian with expected norm squared ||w_z^g||². Its direction is Haar pure and independent of its radius. Hence E_G F_y^g=s_y Ω_{K,m} exactly; no independence between different z is required.

Regard F_y^g as composition of real-linear map L:G↦(G†w_z^g)_z and the block sum map Ψ:(u_z)_z↦Σ_z f_m(u_z). The domain on G has real Frobenius norm, and the intermediate direct sum has sum-of-squares Euclidean norm. The operator norm of L is at most √λ because

Σ_z ||(ΔG)†w_z^g||²=Tr[(ΔG)† σ_y^g ΔG]≤λ||ΔG||_F².

The Hilbert-Schmidt norm of DΨ is computed over the direct sum orthonormal basis, so ||DΨ||_HS²=Σ_z ||Df_m(u_z)||_HS²≤2K C_m² Σ_z ||u_z||². General HS composition inequality ||DΨ L||_HS≤||DΨ||_HS||L||_op gives

E_G ||D_G F_y^g||_HS²≤2K C_m² λ s_y.

Gaussian Poincaré inequality applied to each real coordinate in an orthonormal basis of the finite-dimensional target Hilbert space of Hermitian HS matrices, then summed, yields

E_G ||F_y^g−s_y Ω||_2² ≤ (1/(2K)) E_G||D_G F_y^g||_HS² ≤ C_m² λ s_y.

All maps have at most quadratic growth, derivatives at most linear, so the usual Gaussian Sobolev regularity is immediate. Since both matrices are supported on Sym^m(C^K), rank ≤N, Cauchy-Schwarz on singular values and Jensen give E_G ||F_y^g−s_y Ω||_1≤C_m√(N λ s_y)≤C_m√(Nλ). This is the key spectral-flatness to design upgrade.

For the uncut Gaussian vectors u_z=G†w_{y,z}, we have E_G Σ||u_z||²=1, E_G Σ||u_z^g||²=s_y≤1, and E_G Σ||u_z−u_z^g||²=1−s_y. Thus §2 and Jensen against p_y give

∫p_y E_G ||F_y(G)−F_y^g(G)||_1 dμ≤2C_m√ε.

## 4. Haar isometry and actual Born weighting

Write R=√(K/D)G, with independent variance 1/D complex Gaussian entries. Its polar isometry V=R(R†R)^(-1/2) exists almost surely and is Haar-distributed on Stiefel isometries (left unitary invariance). Set G'=√(D/K)V and E=G'−G. For the exact frame at y, the physical Kraus/record law gives

∫p_y Σ_z ||E† w_{y,z}||² dμ=Tr(E† E)/D,

using ∫p_y σ_y=I_D/D. For singular values s_i of R, ||V−R||_F²=Σ_i(1−s_i)²≤Σ_i(1−s_i²)²=||R†R−I||_F². The elementary Gaussian second moment gives E||R†R−I||_F²=K²/D (diagonal variance 1/D, off-diagonal complex expected squared magnitude 1/D, K² entries). Therefore

E Tr(E† E)/D=E||V−R||_F²/K≤K/D.

The integrated expected summed norms squared of the original vectors G†w and polar-corrected vectors G'†w are exactly one: for G this is isotropy, and for G' even individually ∫p_y Tr(G'†σ_y G')=Tr(G'†G')/D=1. Apply §2 to obtain

∫p_y E||F_y(G')−F_y(G)||_1 dμ≤2 C_m√(K/D).

Combining with §3,

∫p_y E||F_y(G')−s_y Ω||_1 dμ≤C_m[√(Nλ)+2√ε+2√(K/D)].

Let t_y=Tr F_y(G'), so |t_y−s_y|≤||F_y(G')−s_y Ω||_1, and hence ||F_y(G')−t_y Ω||_1≤2||F_y(G')−s_y Ω||_1. But the exact conditional moment T_y equals F_y(G')/t_y (up to complex conjugation) whenever t_y>0. The actual encoded record law weights by p_y t_y, so

E_V E_{encoded y}||T_y−Ω||_1=∫p_y E||F_y(G')−t_y Ω||_1 dμ,

with zero contribution when t_y=0. This proves the claimed inequality. Continuous controls cause no issue: all inequalities apply pointwise in y, integrands are measurable, nonnegative and integrable under normalized actual Born law. The terminal measurement rule is fixed conditional on y, never selected from V; the frame identity holds for each y.

Partial tracing T_y^{(m)} to its first factor gives the actual reference state conditional on y before the terminal measurement (nonselective measurement on system). Partial trace of Ω is I_K/K. Thus the design theorem includes mean reference decoupling from the classical record. Since the fine recorded evolution is efficient, conditional reference+physical output is pure; by Uhlmann, closeness to I_K/K gives a recovery from the quantum output and visible record with average entanglement fidelity tending to one. This last operational conclusion concerns a maximally entangled reference (uniform diamond requires the separate existing expurgation argument if sought); it does not mean every terminal outcome is individually uniformly Haar-random.

## 5. Ordinary monitored Haar consequence and horizon

For the actual iid finite-d monitored Haar brickwork on L sites, D=d^L. The previously audited two-sided full-record spectral AEP at any deterministic diverging sublinear time T(L)=o(L) gives, for every fixed a<h∞, ∫p_y Tr[σ_y 1{σ_y>2^(−a L)}]→0. This is exactly the assumption above with λ=2^(−aL), ε_L→0. The reference dimension K_L may be chosen as floor(2^(rL)) for any r>0 with m r<h∞ (fixed positive integer m). Choose a with m r<a<h∞. Then N≤K_L^m, so N λ→0 exponentially, and K_L/D→0. Therefore an independently chosen Haar random encoder, with probability tending to one over encoder and its actual Born trajectory, has final projected ensemble moment trace-close to the Haar order-m moment on an exponentially large logical reference.

One may choose a deterministic encoder with conditional mean error→0 for any fixed sequence of predetermined terminal measurement rules, including the computational-basis measurement used in projected-ensemble experiments. For fixed K≥2, the same proof supports orders m_L→∞ sufficiently slowly that (m_L+1)√ε_L→0 and (m_L+1)√(N λ)→0; e.g. choose a slow sequence from the known ε_L→0. Thus all fixed moments converge jointly and the conditional projected ensembles converge weakly to Haar on the fixed logical projective space, in probability over encoder/record (compactness and density of polynomial moment tests, if desired). This is for globally Haar-encoded input, not the particular finite-depth local warm-up circuit used in experiments. No quantitative local encoder efficiency, no exact equality of ordinary unencoded ensemble phases, and no extension to exponential T in the entire positive phase is claimed. Existing linear-time high-spectrum rates can also be substituted whenever their exact assumptions are met; the general instrument theorem is horizon-agnostic.

## 6. Sharpness of the general frame criterion and prior art

The m factor in rate is sharp as a WORST-CASE consequence of only a spectral cap and arbitrary fixed terminal frame: take a flat σ=I_R/R on an R-dimensional input subspace, and choose frame w_z=e_z/√R (basis vectors in that subspace). After any encoder the conditional projected ensemble has at most R nonzero atoms, so its mth moment rank ≤R. Haar Ω has N=binom(K+m−1,m) equal eigenvalues on the symmetric subspace. Its trace distance in half-trace-norm convention to any rank≤R state is at least max(0,1−R/N) by testing the latter's support projection. With R≈2^(aL), K≈2^(rL), fixed m and mr>a, that lower tends to one. This is not a converse for the specific Haar monitored circuit or computational-basis frame there; it only shows no better universal cap-only theorem is possible.

Mandal and Roy, arXiv:2611.17322v1 (Nov. 2026), https://arxiv.org/abs/2611.17322, analyze trajectory ensembles and projected ensembles across measurement-induced purification transitions, with a fixed small reference scrambled into the system by a local warm-up circuit. Their Haar projected ensemble mixed-phase conclusion is tied to deep thermalization/observations and not the general high-spectrum conditional design inequality above. The present proof instead gives a rigorous implication for random GLOBAL isometric encoding from a spectral AEP, and allows exponentially large logical reference dimensions with m-dependent rate. It does not prove their full phase transition or their warm-up protocol, and should not claim discovery of projected ensembles or the mixed-phase Haar-design phenomenon. Related established projected-ensemble/deep thermalization literature includes Ippoliti–Ho, PRX Quantum 4,030322 (2023), and Mark et al., PRX 14,041051 (2024). The Gaussian Poincaré, Haar polar decomposition, moment support, and Gaussian vector isotropy are standard tools; priority of this exact conditional frame bound and rate implication remains to be compared with that literature. No broad textbook score or exponential-memory claim.

## 7. Direct Haar Poincaré proof (no polar correction)

A second proof gives a slightly sharper structural result and enables local warmup. For good frame write q_z=||w_z^g||² and ξ_z=w_z^g/√q_z for q_z>0, so Σ q_z |ξ_z><ξ_z|=σ^g, Σq_z=s≤1. Use V=U E_K, with E_K the inclusion of first K coordinates, U Haar on U(D). Set u_z=√(D/K) E_K† U†ξ_z. The unnormalized good moment is F=Σ q_z f_m(u_z) as previously defined; the normalized-frame method avoids tiny weights.

Consider the weighted direct sum of u_z, with squared real Euclidean norm Σq_z||u_z||². The map U↦(u_z)_z has derivative operator norm at most √(D λ/K): for any tangent variation ΔU,

Σq_z ||√(D/K)E_K†(ΔU)†ξ_z||² ≤ (D/K) Tr[(ΔU E_K)† σ^g (ΔU E_K)] ≤ (D/K) λ ||ΔU||_F².

The derivative of the weighted sum Ψ((u_z))=Σq_z f_m(u_z) as a map into HS matrices has squared HS norm ≤2K C_m² Σq_z||u_z||². Indeed a real orthonormal basis in coordinate z has vectors scaled by q_z^(−1/2), so its contribution is q_z ||Df_m(u_z)||_HS². Consequently E||D_U F||_HS²≤2D C_m² λ s, using E||u_z||²=1 and HS composition. Restrict to SU(D), since F is invariant under global phase. On SU(D) with the real Frobenius bi-invariant metric, Ricci tensor is (D/2)g (Killing form equals 2D Tr(XY), Ricci equals minus one fourth of it). The standard Lichnerowicz Poincaré inequality gives variance constant at most 2/D, applied coordinatewise to the HS-valued F. For reference see the Meckes notes on compact classical groups, https://case.edu/artsci/math/mwmeckes/elizabeth/Haar_notes.pdf, curvature constants. Thus

E_Haar ||F−s Ω||_2²≤4 C_m² λ s,
E_Haar ||F−s Ω||_1≤2 C_m√(Nλ).

The same actual Born clip comparison costs ≤2 C_m√ε (expected norm loss follows exact Haar first moment), and terminal normalization costs a factor 2 as in §4. This yields an alternative bound 4 C_m(√(Nλ)+√ε) with no Gaussian polar correction and no added K/D term. Both versions are valid. D=1 is trivial separately. This section does not rely on the derivative of U through ambient matrices being an exact tangent basis: restriction to any real tangent orthonormal basis only decreases HS norm.

## 8. Fixed-order unitary designs suffice for growing logical dimension

For the same normalized good frame define polynomial moment W=Σq_z g_m(u_z), where g_m(u)=(|u><u|)^⊗m. Write R=||u||² for a fixed unit ξ. Under Haar U the moments are

β_j=E R^j=(D/K)^j (K)_j/(D)_j,

by the Beta(K,D−K) law of the first K coordinates of a uniform complex unit vector; (K)_j is the rising factorial, with K=D interpreted by R=1. Radius and direction independent and uniform direction on C^K, so E W=β_m s Ω. For fixed j, 1≤β_j≤(1+(j−1)/K)^j, hence β_j−1≤c_j/K uniformly K≥1, and β_{2m−1}≤c'_m. (For j=1 equality.) Moreover

||f_m(u)−g_m(u)||_1=|R−R^m|,   E_Haar |R−R^m|²=β_2−2β_{m+1}+β_{2m}≤O_m(1/K).

The derivative bound for g_m is ||Dg_m(u)[h]||_2≤2m ||u||^{2m−1}||h||. Apply §7 with g_m in place of f_m: E squared HS derivative is ≤2D (2m)² λ s β_{2m−1}. Haar Poincaré implies

E_Haar ||W−β_m s Ω||_2²≤4(2m)² λ s β_{2m−1}=O_m(λ).

Every entry of W and every squared HS fluctuation is polynomial in U,U† of balanced bidegree at most (2m,2m); the same is true of (R−R^m)^2. Therefore an exact unitary 2m-design has identical mean, HS fluctuation, and radial comparison. One can transfer the HS bound before taking trace norm (essential: transferring a trace-norm comparison via √N would be too weak). Clip comparison only needs exact 1-design. The same actual Born normalization proves for an exact unitary 2m-design and K→∞,

E_enc E_encoded y ||T_y^(m)−Ω||_1≤O_m(√(Nλ)+K^(−1/2)+√ε).

### Approximate unitary designs and exact error accounting

Define inverse-moment twirl Φ_j^ν(X)=E_{U∼ν} U†⊗j X U^⊗j. Assume ||Φ_j^ν−Φ_j^Haar||_diamond≤δ for 1≤j≤2m. It suffices to impose this for j=2m since trace-norm-preserving padding by maximally mixed systems and partial trace give lower moments. Reversing the U convention of an ordinary local unitary circuit is harmless (reverse gate order; Haar inverse has same law). The following bounds use only trace norm on positive inputs and test operators of norm ≤1; no assumption of TV-closeness of unitary measures.

- For the mean of W, each rank-one ξ term is a compression by E_K^⊗m of the inverse twirl at order m, then multiplied by (D/K)^m. Thus ||E_ν W−β_m s Ω||_1≤s(D/K)^m δ.
- For Tr W², expand the sum over z,z'. Each term is a swap test on the compression of the 2m-fold inverse twirl of |ξ_z><ξ_z|^⊗m⊗|ξ_z'><ξ_z'|^⊗m. This positive input trace equals 1. Swap has op norm 1; the scale is (D/K)^(2m), and sum of coefficient q_z q_z' equals s². Thus |E_νTr W²−E_HaarTr W²|≤s²(D/K)^(2m)δ.
- Expand ||W−β_m s Ω||_2²=Tr W²−2β_m s Tr WΩ+β_m²s²Tr Ω². Since ||Ω||∞≤1 and β_m is bounded by a constant depending only on m, the first two estimates give E_ν||W−β_m s Ω||_2²≤O_m(λ+δ(D/K)^(2m)). Convert to trace norm via √N and add |β_m−1|s≤O_m(1/K).
- A scalar radius moment E_ν R^j differs from β_j by at most δ(D/K)^j, by the same compression with trace test. Hence E_ν |R−R^m|²≤O_m(1/K)+4δ(D/K)^(2m). By the exact radial trace-norm difference above and Jensen, E_ν||F−W||_1≤s√[O_m(1/K)+4δ(D/K)^(2m)].
- For clip comparison, the integrated uncut and clipped projected-vector squared norms are ≤1 for EVERY isometry, using ∫p_y σ_y=I_D/D (uncut equality). The approximate first inverse moment gives E_ν∫p_y Σ_z||u_{uncut,z}−u_{good,z}||²≤(1+δ D/K) ε, because for a positive bad covariance of trace e_y, its compressed inverse twirl differs in trace from Haar by at most δ e_y; multiply by D/K then average. The homogeneous f_m comparison costs ≤2C_m√[(1+δD/K)ε].

Finally normalize under encoded Born law as in §4. Absorbing constants depending only on m gives

E_enc E_encoded y ||T_y^(m)−Ω||_1 ≤ C'_m [√{N(λ+δ(D/K)^(2m))}+K^(−1/2)+√{(1+δD/K)ε}].

No claim of good individual unnormalized history weights is needed. For ordinary fixed local dimension d, D=d^L, K≈2^(rL), fixed m with mr<a<h∞, λ=2^(−aL), ε→0, take δ=e^(−cL) for sufficiently large constant c (e.g. c=4m ln d suffices because N≤K^m and K≤D). Thus local random warmup approximating a fixed-order inverse 2m-design at exponential accuracy proves the same exponentially large reference PE-design theorem.

## 9. Linear-depth local Haar warmup

Brandão–Harrow–Horodecki, arXiv:1208.0692 Theorem 5(2) and Corollary 6(2), https://arxiv.org/abs/1208.0692, establish a parallel nearest-neighbor Haar random circuit fixed-order moment operator gap bounded below by a positive constant c_{d,t} independent of L (even L, fixed d,t). Their parallel step randomly chooses one of the two open-chain disjoint matchings. To pass to deterministic alternating brickwork, let P,Q denote the two Haar moment layer projectors on vectorized t-copy operator space. Both are orthogonal projections (Haar twirls). The Haar global projector H is the common fixed space; on H^⊥ the average (P+Q)/2 has norm ≤1−c_{d,t}. For x∈ran(P)∩H^⊥ with ||x||=1, ⟨x,(P+Q)x/2⟩=(1+||Qx||²)/2≤1−c, so ||QP−H||≤√(1−2c)<1 (take c≤1/2). Therefore alternating pairs of independent layers contract Hilbert-Schmidt moment operator deviation exponentially in depth. If the ring odd matching includes one extra seam pair, its moment projector commutes with all other odd terms and only reduces the norm; global Haar invariants are preserved. Thus the contraction extends to genuine even ring brickwork. Reversed layer order gives the inverse twirl contraction as needed.

For j≤2m, moment superoperator is on D^j-dimensional Hilbert matrices. Standard finite-dimensional bound ||S||_diamond≤D^j||S||_{1→1}≤D^(3j/2)||S||_{2→2} for linear map S (diamond ancilla dimension D^j suffices; use output trace norm ≤√(D^j) HS and input HS ≤trace). This is a conservative dimension-factor bound, enough here. Therefore exponential δ=e^(−c' L) at fixed j,d is achieved at depth C_{d,m,c'} L, genuinely linear. One may also use open-chain warmup directly. Choose logical K=d^k for integer k≈rL/log₂d, prepare k maximally entangled pairs with reference and remaining physical input pure product, and apply independent ordinary local measurement-free Haar warmup. Subsequent monitored evolution is exactly as in §5. The conditional PE theorem now holds in probability with physical linear-depth encoding, at exponential logical K and rate mr<h∞. This does not require implementing an arbitrary global Haar, and still does not prove the PE theorem for ANY fixed linear-depth constant, nor any claim of exponential-time passive memory. Decoupling-based use of local designs for encoding is established prior work; the specific conditional order-m PE conclusion from high-spectrum AEP is the proposed new connection.

## 10. Fixed small reference and local warmup (order of limits)

When K is fixed, radial fluctuation does not vanish under Haar, so replacing f_m by g_m gives a nonvanishing comparison and one must not claim exact 2m-design is sufficient. For any fixed K,m and target tolerance η>0, one can instead choose a real polynomial P(R) such that

E_{R∼Gamma(K,rate K)} (R−R^m P(R))² < η².

Proof: polynomials are dense in L² of the finite measure R^(2m) dGamma(K,rate K). If a function were orthogonal to all polynomials, the signed measure given by it times this measure has Laplace transform analytic on Re t<K/2 by Cauchy-Schwarz. Its derivatives at zero all vanish, hence analytic uniqueness and uniqueness of Fourier transform imply measure zero. Apply density to R^(1−m), whose squared weighted norm is E R²<∞. Haar radius moments β_j converge to those of this Gamma law as D→∞ fixed K. Therefore under Haar, the radial polynomial approximation error tends to <η² in L².

Use polynomial g_{m,P}(u)=P(R)(uu†)^⊗m (not necessarily positive; used only to compare moments). Its trace-norm difference from f_m is |R−R^mP(R)|. Its derivative has a polynomial-in-radius bound of fixed degree (depends on P,m), hence expected squared derivative is bounded uniformly in D for fixed K via β_j, and §7 proves its weighted frame moment has HS variance O_{m,P,K}(λ). Its mean under Haar is s b_{m,P,D} Ω with b=E R^mP(R), and |b−1|≤√E(R−R^mP(R))². All polynomial moments, squared HS fluctuations and radial error require fixed inverse-design order at most 2(m+deg P), with error bounds as in §8 multiplied by coefficient constants. Thus for fixed η choose sufficiently accurate fixed-order inverse design, implemented by linear-depth warmup in §9, and obtain limsup of mean conditional order-m PE distance bounded by O(η). The original clipped-spectrum error still vanishes. To conclude vanishing PE error for fixed small K, take η→0 slowly via a diagonal sequence of warmup depth constants (not necessarily O(L) with a single fixed constant). For any fixed desired tolerance one fixed constant linear depth suffices. This order distinction is important in relation to Mandal–Roy's particular small-reference warmup protocol. No extrapolation to local warmup at all p or exponential horizons.


## 11. Exact rate law for an optional scrambled terminal orthonormal measurement

This is a MODIFIED experimental protocol, not the native computational-basis terminal measurement in §§1–10. At the predetermined stopping time, after the complete monitored record y, allow one additional independent measurement-free unitary on the D=d^L physical output, then an orthonormal basis measurement with exactly D possible outcomes. Reference dimension K=d^k, rate r=(log₂K)/L. Define achievable order-m design rate to mean there is a sequence of deterministic initial isometries (or random ensembles from which one can select good seeds), and such a terminal measurement, for which the mean over actual recorded trajectory and terminal-basis seed of conditional projected mth moment trace distance to Ω_{K,m} tends to zero. The final outcome is used in the projected ensemble, not additionally conditioned upon when evaluating its moment. The native monitored segment is unchanged and length T(L)→∞, T=o(L).

For this specifically defined protocol,

C_PE,m = min(h∞, (log₂d)/m)

as a supremum of achievable rates, for fixed positive integer m. This is an exact rate law in the stated operational sense; it does not give the exact design rate for the unscrumbled native terminal basis or an exponential monitored lifetime.

### Achievability

Choose r<min(h∞,log₂d/m), r>0. The m=1 theorem (§§1–9) applied to the native monitored process gives a deterministic encoder (e.g. selected local warmup circuit seed) for which mean reference trace difference E_{encoded y}||ρ_R(y)−I_K/K||_1→0; ρ_R(y) is the conditional reference state before any terminal measurement. The fine monitored trajectory is pure on reference+physical output. By Uhlmann, choose for each y a comparison pure state |Φ_{W_y}>=K^−1/2 Σ_i |i>_R W_y|i>, where W_y:C^K→C^D is an isometry, with root fidelity at least 1−0.5||ρ_R(y)−I/K||_1 to the actual |ψ_y>. Adjust its global phase so overlap nonnegative. Then ||ψ_y−Φ_{W_y}||_2²≤||ρ_R(y)−I/K||_1. No physical operation depending on W_y is required; this is only a comparison state.

For any unitary U and terminal computational outcome z, define the unnormalized reference amplitude vectors a_z=(I_R⊗<z|U)|ψ_y>, b_z=(I_R⊗<z|U)|Φ_{W_y}>. Their squared norms are actual terminal outcome probabilities. By completeness of the measurement, Σ||a_z||²=Σ||b_z||²=1 and Σ||a_z−b_z||²=||ψ_y−Φ_{W_y}||_2². Thus the actual and comparison projected mth moments differ in trace norm by at most 2 C_m||ψ_y−Φ_{W_y}||_2 by §2. This estimate is uniform in U and y; its average over actual Born y tends to zero by Jensen.

Now select U independently Haar on U(D). For each fixed y, U W_y is exactly a Haar isometry, regardless of W_y. The comparison projected ensemble consists of rows of that isometry, each conjugated and scaled by K^−1/2. Apply the general theorem of §1 to the flat computational frame w_z=|z>/√D, σ=I_D/D, λ=1/D, ε=0, no intermediate history; u_z=(U W_y)†|z>/√K, its total norm-square sum is exactly 1. This yields expected comparison moment deviation ≤4(m+1)[√(N/D)+2√(K/D)]→0 since K^m/D→0. The direct Poincaré §7 bound also works. The convergence is uniform in y, so actual conditional PE deviation tends to zero.

The same terminal scrambling can be implemented as an independent measurement-free LINEAR-depth local Haar circuit, by using an approximate inverse 2m-design with δ=e^(−cL) as in §§8–9 and K→∞. The moment distribution of U W_y is a fixed right multiplication of the corresponding Stiefel embedding, so inverse twirl error is unchanged (unitary conjugation preserves diamond norm). All bounds uniform in W_y. This modifies the terminal protocol only: it does not claim the raw native terminal basis attains this sharper rate. If h∞=0 the zero supremum is trivial (one-dimensional reference); all positive-rate statements strict inequalities.

### Converse

First, any orthonormal terminal measurement has at most D nonzero pure-reference atoms conditioned on y and the terminal-basis seed. Its mth moment rank ≤D. The uniform Haar moment has N=binom(K+m−1,m) equal nonzero eigenvalues, so half trace distance to any rank≤D state is at least (1−D/N)_+. If r>log₂d/m, then D/N→0 and no design convergence is possible even with record/encoder-adapted terminal basis.

Second, partial trace of the terminal moment to its first factor gives the reference state before terminal measurement, independently of which complete terminal unitary/measurement is chosen. The Haar moment's first marginal is I_K/K. By trace contractivity, conditional order-m design convergence implies E_y ||ρ_R(y)−I_K/K||_1→0. For a pure fine trajectory this implies entanglement-fidelity recovery from physical output plus y (compare via Uhlmann to |Φ_W>, apply W† on its image and any trace-preserving completion). Thus the previously audited exact ordinary monitored spectral converse at diverging T=oL, or the arbitrary-encoder capacity theorem specialized to isometries, requires r≤h∞. This uses only entanglement fidelity for a maximally entangled code input, not an unjustified uniform diamond upgrade. The terminal measurement itself is not used as a quantum decoder.

Combining bounds gives the claimed supremum in the explicitly defined scrambled-terminal protocol. A general terminal POVM with more than D outcomes would change the separate atom-count bound, so the orthonormal-measurement restriction is essential. No design rate beyond these strict-achievable/supremum statements or efficiency of classical decoder computation is claimed.

The conditional row-design construction from a globally random measurement and a maximally entangled state is related to established deep-thermalization/projected-ensemble results, including Ippoliti–Ho PRX Quantum 4,030322 (2023), and the earlier Mandal–Roy context. The proposed contribution is the precise order-m rate law tied to actual monitored Haar spectral AEP and optional local terminal/initial warmups, not invention of the Haar projected ensemble mechanism.

## 12. Frame-moment criterion for the native unscrumbled terminal measurement

The following further sufficient condition clarifies mathematically which property of actual native terminal frames could improve the factor 1/m without optional terminal scrambling. For the good frame as in §7 let

F_j(y)=Σ_z q_z |ξ_z><ξ_z|^⊗j,    j=1,...,m,    q_z=||w_z^g||²,    ξ_z=w_z^g/√q_z,

ignoring zero weights. F_j has trace s_y≤1 and F_1=σ_y^g. Define the mean frame purities B_j=∫p_y Tr F_j(y)^2 dμ. Then for a Haar initial isometry,

E_enc E_encoded y||T_y^(m)−Ω||_1 ≤ O_m(√(Σ_{j=1}^m K^j B_j)+K^(−1/2)+√ε+√(K/D)).

Proof: take Gaussian matrix G as in §3 and normalized-frame vectors u_z=G†ξ_z. Let W=Σ q_z (u_z u_z†)^⊗m (polynomial moment). For fixed z,w put c=<ξ_z,ξ_w> and x=|c|². The joint circular Gaussian vectors have v=u_w=c' u_z+√(1−x)g, where c' is c or its conjugate according to convention, with |c'|²=x and g independent isotropic Gaussian variance 1/K per component. Conditional on u_z, R=||u_z||², the inner product <u_z,v> has mean c'R and circular Gaussian noise variance (1−x)R/K. Expanding |μ+noise|^(2m), only equal powers of noise and conjugate survive; kth circular complex Gaussian absolute moment equals k! variance^k. Thus with β^G_l=(K)_l/K^l the Gamma radius moments,

E|<u_z,v>|^(2m)=Σ_{j=0}^m binom(m,j)^2 (m−j)! x^j (1−x)^(m−j) K^(−(m−j)) β^G_{m+j}.

The term j=0 at x=0 equals m! K^(−m) β^G_m = (β^G_m)^2/N, exactly the HS squared norm of β^G_m Ω. Therefore its difference from this constant is nonpositive for every x∈[0,1]. Subtract mean W=β^G_m s Ω, expand HS variance via Tr W², and bound all j≥1 terms with (1−x)^(m−j)≤1 and bounded β^G_{m+j}. This gives

E||W−β^G_m s Ω||_2²≤C_m Σ_j K^(−(m−j)) Σ_{z,w} q_z q_w |<ξ_z,ξ_w>|^(2j)
=C_m Σ_j K^(−(m−j)) Tr F_j².

Convert to expected trace norm via √N≤K^(m/2). Gamma radial comparison E|R−R^m|²=O_m(1/K) by its exact rising factorial moments, so f_m moment differs from W by trace error O_m(K^−1/2), with mean scalar correction β^G_m−1=O_m(1/K). Integrate base p_y and Jensen. Add exact good-frame clipping comparison and Gaussian polar correction from §§3–4, and normalize with actual Born law. This proves the displayed bound. No independence of different frame atoms is assumed, and the uneven q_z weights are accounted exactly. This sharper estimate could in principle establish the native unscrumbled rate near min(h∞,log₂d/m) if one can prove B_j=2^{−L min(j h∞,log₂d)+o(L)} or a comparable upper for j≥2. The spectral AEP alone only bounds F_1 and gives B_j≤B_1≤λ by |overlap|^(2j)≤|overlap|²; orthonormal flat frames realize this worst case. No such high-moment native frame bound has yet been proved. This criterion is not an actual phase closure.


## 13. Method obstruction: local Haar terminal bases do not guarantee higher-frame delocalization

This is an arbitrary-state / terminal-protocol obstruction, not a claim about the typical stationary monitored Haar ensemble.

Let q=d²≥4 and n=L/2 matching pairs. Choose a small fixed relative Hamming distance δ_0∈(0,1−1/q) and a positive natural-log code rate ρ with

ρ<ln q−H(δ_0)−δ_0 ln(q−1),    2ρ<δ_0 ln(4/π).

Here H is the binary entropy in nats; the right sides can be positive for small δ_0. The elementary greedy q-ary Hamming packing bound gives code C⊂[q]^n with cardinality R≈e^(ρ n), minimum distance ≥δ_0 n−O(1). Restrict to exactly R codewords if needed. Consider the maximally mixed density on the physical span of those computational codewords, with purification |Ψ>=R^−1/2 Σ_{c∈C}|c>_ref|c>_phys. It has completely flat spectrum and extensive entropy ln R, which is the strongest possible high-spectrum cap at that rank.

Use independent Haar U(q) on each pair and then computational-basis terminal measurement, all basis seeds known. This is precisely a product local Haar final basis (no global scrambling). For the underlying classical input symbol a and local controls U, outcome z has likelihood |U_{z,a}|². For distinct symbols a,b, the Bhattacharyya coefficient of the joint (U,z) classical law is

Σ_z ∫ sqrt(|U_{z,a}|² |U_{z,b}|²)dU = π/4.

Indeed a Haar row's squared moduli have Dirichlet(1,...,1) law, with E sqrt(p_a p_b)=Γ(q)Γ(3/2)^2/Γ(q+1)=π/(4q). Equal symbols give coefficient 1. Thus for distinct codewords c,c', the coefficient is (π/4)^(Ham(c,c'))≤exp[−δ_0 n ln(4/π)+O(1)]. The maximum-likelihood decoder of uniform codeword given complete terminal basis seeds and outcomes has error averaged over input and seeds at most (R−1) times this coefficient: the probability under c that likelihood of c' is at least c's is bounded by the pair Bhattacharyya integral, then union. Consequently error Pe≤exp[−n(δ_0 ln(4/π)−ρ)+O(1)]. In particular R Pe→0 by the chosen 2ρ condition.

For each basis seed U and terminal outcome z the reference collapses to pure |ψ_z>, whose squared coordinate magnitudes are posterior classical codeword probabilities (same Born normalization). The optimal decoder's label ĉ(z,U) maximizes that magnitude. With conditional error Pe(U), the terminal weight of outcomes with max posterior <1−η is ≤Pe(U)/η. For two remaining outcomes assigned same label, absolute inner product of normalized reference kets is ≥1−2η by triangle, separating the common codeword coordinate from all others. Hence

Tr F_j(U)^2 ≥ (1−2η)^(2j) (sum of good outcome weights)^2/R

by Cauchy-Schwarz over the R groups of decoded labels. Average over U and take η=sqrt(Pe)→0 (if Pe=0, take any η→0). This proves E Tr F_j(U)^2≥(1−o(1))/R for every fixed j. The reverse bound Tr F_j²≤Tr F_1²=1/R is automatic from overlap powers. Thus high frame moment purities can remain at their first-moment scale even after actual independent local Haar terminal bases; a flat global spectrum alone plus local basis randomness cannot imply the improved j-dependent exponent sought in §12.

One can strengthen this to a rate obstruction for ANY initial isometric subcode in this flat R-dimensional input model. Let W_C:C^R→C^(q^n) be the computational codeword isometry. For each basis U define frame vectors w_z=W_C†U†|z>/√R, q_z=||w_z||² (this q_z is an outcome weight, not the local dimension q). Their frame is I_R/R. Let v_z be the vector √q_z e_{ĉ(z,U)} with phase chosen to minimize ||w_z−v_z||; then Σ_z||w_z−v_z||²≤2 Pe(U) because 1−sqrt(posterior max)≤1−posterior max. For any K≤R and any isometry V:C^K→C^R encode the reference into subcode W_C V. The actual terminal amplitudes u_z=√(R/K)V†w_z have sum squared norms exactly 1 for every U. Comparison amplitudes u'_z=√(R/K)V†v_z group into at most R distinct normalized rank-one directions. Uniform in V,

E_U Σ||u_z−u'_z||² ≤2(R/K) Pe ≤2R Pe→0.

Therefore by §2 and Cauchy-Schwarz (the comparison expected sum squared norms is bounded by 2+o(1) since actual norm sum=1), the projected moment is close in mean trace norm to the unnormalized comparison moment Σ f_m(u'_z). Its trace is close to 1 by the same trace-norm bound; normalize it, losing at most that error (zero-trace events bounded by the error and can be assigned arbitrary comparison rank-one state). The normalized comparison has rank≤R. Thus if K^m/R→∞ for fixed m, the actual mean trace distance to Ω tends to 2, by its rank support test and triangle. This demonstrates that no universal native product-Haar terminal strengthening beyond the m-factor can follow merely from cap/flatness assumptions. The special code ensemble is not shown typical under ordinary monitored Haar histories; arbitrary-state obstruction only. It leaves open whether actual late-time native frames have much better delocalization, and has no phase-wide lifetime implication.


## 14. Independent audit and primary priority correction (24 December 2026)

Independent written-proof audit PASS §§1–13: differentiated homogeneous moment map, Gaussian and Haar Poincaré HS factors, good-frame clipping, exact isometry polar and Born normalization, approximate inverse unitary design moments, BHH parallel layer gap and deterministic alternating/ring transfer, fixed-K radial polynomial density, optional scrambled capacity/converse, native higher-frame Gaussian moments and arbitrary-state classical-code obstruction were independently checked. No full Lean verification.

Important priority correction: Mok, Haug, Ho and Preskill, *Nature Is Stingy: Universality of Scrooge Ensembles in Quantum Many-Body Systems*, PRX 16, 041003 (2026), arXiv:2601.00266, https://arxiv.org/abs/2601.00266, Theorem 3 Eq.(20) already establishes approximate Scrooge m-designs from arbitrary bipartite states and an approximate unitary 2m-design terminal scrambled measurement. For π_K as the first marginal its bound yields the same K^m/D rate condition, and they cite Wilming–Roth for the exact-Haar scrambled-basis version. Thus §11 is a monitored protocol rate corollary of existing scrambled-basis theory plus audited spectral/TE capacity results and the simple atom-count converse. Our proof does not claim a new terminal scramble mechanism.

Their Theorem 2 Eq.(17) establishes generalized projected Scrooge designs from a global Scrooge 2m-design generator. Our conditional Gaussian code with actual Born norm adjustment is exactly a special product covariance Scrooge ensemble with global covariance π_K⊗ρ_{output,y}. Their general stated Theorem 2 estimate is weaker in this special case, but crucially their Appendix D Lemma 7 Eq.(D1) for the unnormalized generator has a sharper expression: specialized to product covariance, fixed m, and K≫1, it gives O_m(√(K^{m−1}/D_output+K^m Tr ρ_output²)+1/√K). This already gives the same growing-K rate r<a/m under a high-spectrum cap ρ_output≤2^(−aL)I (the Gaussian radial adjustment is standard). Hence no claim that this rate or general projected-design phenomenon was unknown before the present note. Their Corollary 1 treats the global fully flat Haar-design generator case.

The present supporting contribution is a concise direct weighted-frame Gaussian/Haar Poincaré proof including fixed small K (no 1/√K normalization remainder for exact Haar), arbitrary rank-one frames, exact Born-record conditioning and smooth spectral clipping of actual isometric encoders, an elementary higher-frame purity criterion and local-product Haar obstruction, and explicit application to the audited ordinary monitored Haar spectral AEP. Historical priority of particular quantitative refinements requires further specialist comparison, including their Appendix D and other deep-thermalization papers. The optional scrambled protocol and local unitary-design preparation use established literature. No new broad phase theorem, 10/10 rating, or new portfolio family claim.

