# Removing the geometric rank restriction: entropy-slack criterion for global Haar two-stage complete forgetting
Private R72 continuation, 27 December 2026. This strengthens `GLOBAL_HAAR_BOUNDED_KRAUS_RANK.md`: the condition k²<d is unnecessary. A dyadic Schmidt decomposition with asymmetric cross-probe supremum and rank-sensitive group concentration removes the full K² net. No historical priority claim; global Haar macrostep is not shallow local computation.

## Theorem
Fix CPTP channels A,M:M_d→M_d. Suppose A has a finite Kraus decomposition with L operators each of rank≤k. Let σ=M(I/d) and J_M normalized Choi. If

    S(J_M)−S(σ)>ln k,

then on n sites, A^⊗n preceded by any global unitary, followed by independent global Haar U on D=d^n, then M^⊗n, converges to the σ^⊗n replacer in quenched complete half-diamond with exponentially small error except probability tending to zero superexponentially. This is uniform over arbitrary input/reference and preunitary. No condition k²<d. The entropy slack itself implies k<d by S(J_M)≤S(σ)+ln d. As before, for A=M nonreplacer satisfying the assumptions, exact macro-depth2 follows from the one-layer min-replacer converse in sibling note.

## 1. Notation and uniform CP truncation/tail controls
Let K=k^n. Every Kraus word of A^⊗n has a fixed output range V of dimension ℓ≤K; there are at most L^n such ranges. Pick δ>0 so Δ:=S(J_M)−S(σ)−ln k−2δ>0. Let J_typ be spectral truncation of J_M^⊗n to eigenvalues exp[−n(S(J_M)±δ)], missing trace β_J exponentially small. It defines T=T_n≤_cp M_n:=M^⊗n, trace-nonincreasing. Write L_n=M_n−T≥_cp0. Let P output typical projection for σ^⊗n with rank R≤exp[n(Sσ+δ)] and tail β_out exponentially small. These are the previous proofs' typicality constructions, no lower eigenvalue assumption; ||T||_F²≤D² exp[−n(S(J_M)−δ)].

Choose η=e^(−α n) with 0<α<½(ln d−ln k), so Dη²≫K n. For each fixed unit vector w∈V the functions

    U ↦ Tr[L_n(Uww†U†)],
    U ↦ Tr[(I−P) M_n(Uww†U†)]

have means β_J,β_out, respectively, by Haar first moment. Both are in [0,1], since L_n trace-nonincreasing CP and I−P effect; both are 1-Lipschitz in unnormalized HS metric on U (trace-distance bound for pure states) and 1-Lipschitz in w for each U. Choose Euclidean η-net of each unit sphere V, size≤(1+2/η)^(2ℓ). Mean-centered Haar U(D) concentration gives tail≤2 exp(−c Dη²) for each such function, with absolute c>0. Union over at most 2L^n nets costs ≤4L^n(1+2/η)^(2K) exp(−cDη²), superexponentially small. On remaining event, every pure or mixed state supported in any V has missing mass≤a:=β_J+2η and output atypical mass≤b:=β_out+2η. The latter extension uses convexity of scalar expectation. The functions depend only on system marginal, hence same holds for arbitrary supported joint pure or mixed states including reference.

## 2. Uniform bound on near-flat cross probes: asymmetric supremum avoids K² net
For a branch V of dimension ℓ, call a normalized pure joint vector ψ_r∈V⊗C^r a flat-rank-r probe if rank of Schmidt decomposition r (or at most r) and largest reduced system eigenvalue ≤2/r. This covers each dyadic block used below. For r≤s≤ℓ and fixed flat ψ_r, allow arbitrary flat ψ_s∈V⊗C^s. The rectangular cross operator X=|ψ_r><ψ_s| maps V⊗C^s→V⊗C^r, and its trace and Hilbert–Schmidt norms are both1. Extend system maps to rectangular reference matrices entrywise. Define centered T-map on these operators

    Ξ_T(U)(X)=(T Ad_U⊗id)(X)−T(I/D)⊗Tr_sys X,

with identity reference understood rectangular; its projected form is PΞ_T(U)(X)P (project physical output on both sides). Define real nonnegative function

    g_{ψ_r,s}(U):=sup_{flat ψ_s} ||PΞ_T(U)(|ψ_r><ψ_s|)P||_1.

### Mean bound using a fixed maximally entangled full branch on the second side
Let Ω_V=(1/√ℓ)Σ_{j=1}^ℓ v_j⊗|j> be fixed full Bell vector for any orthonormal basis of V. Every flat ψ_s can be written (I⊗C_s)Ω_V with C_s:C^ℓ→C^s and ||C_s||∞=√ℓ·√λmax(ψ_s)≤√(2ℓ/s), by identifying coefficients in that basis. Thus |ψ_r><ψ_s|=|ψ_r><Ω_V|(I⊗C_s†). Since Ξ_T acts on system only (including the comparator partial trace formula), it commutes with right reference multiplication. Hence pointwise

    g_{ψ_r,s}(U)≤√(2ℓ/s) ||P Ξ_T(U)(|ψ_r><Ω_V|) P||_1.

The last rectangular operator has rank≤r R (left reference dim r, output typical rank R), regardless of ℓ. For fixed rectangular X_0=|ψ_r><Ω_V| expand X_0−(I/D)⊗Tr_sys X_0 =Σ_{i≥1}F_i⊗C_i in traceless orthonormal Hermitian system basis. Reference coefficients are rectangular complex, but Hilbert–Schmidt orthogonal expansion and ∑||C_i||²_2≤||X_0||²_2=1 still hold, since subtraction is HS orthogonal projection removing identity basis term. Haar twirl on traceless real system coefficients is scalar; extending to complex rectangular coefficients gives

    E||Ξ_T(U)(X_0)||²_2 = ||B_T||²_F/(D²−1)·||X_0−(I/D)⊗Tr_sys X_0||²_2
                           ≤ 2 e^(−n(S(J_M)−δ)).

Derivation: average system-output Gram of T Ad_U on traceless basis is scalar by irreducibility and normalized trace, and cross terms in rectangular coefficient Gram vanish under that scalar. No TP requirement on T. P compression does not increase HS norm. Therefore

    E g_{ψ_r,s}(U)≤ √(2ℓ/s) √(rR) √(2e^(−n(S(J_M)−δ)))
                    ≤2√K exp[−n(S(J_M)−Sσ−2δ)/2]
                    =2 exp(−nΔ/2).

The inequality r≤s was critical. This upper is uniform in r,s and fixed ψ_r. Notice we used Choi truncation/projected cross for the mean, so no exponentially amplified tail or discarded Kraus mass appears here; these are controlled separately by section1.

### Rank-sensitive concentration of the supremum itself
For fixed ψ_r and any flat ψ_s, the difference of U,U' cross operators before T is bounded by the sum of Euclidean deviations on the two unit vectors:

  ||(U⊗I_r)|ψ_r><ψ_s|(U†⊗I_s)−(U'⊗I_r)|ψ_r><ψ_s|(U'†⊗I_s)||_1
  ≤ ||((U−U')⊗I_r)ψ_r||_2 + ||((U−U')⊗I_s)ψ_s||_2
  ≤ (√(2/r)+√(2/s))||U−U'||_F≤2√(2/r)||U−U'||_F.

The last estimate uses Tr[(U−U')†(U−U')ρ_sys]≤λmax(ρ_sys)||U−U'||²_F. Trace-nonincreasing CP map T contracts trace norm of all operators (adjoint subunital CP contracts operator norm), including rectangular reference block by embedding into a square reference. Output projection also contracts. Comparator term independent of U. Thus the same Lipschitz constant holds for g, because supremum of uniformly Lipschitz real functions has that Lipschitz bound. Critically we concentrate this supremum itself, not a net over all large-rank ψ_s. Haar group concentration gives

    Pr[g_{ψ_r,s}(U)>2e^(−nΔ/2)+η]≤2 exp(−c_1 D r η²),

c_1 absolute (absorbing 8 into constant).

For each r≤ℓ take η-net within the flat probe set in V⊗C^r, size≤(1+2/η)^(2ℓr)≤(1+2/η)^(2Kr) by volumetric packing. Net points are themselves flat because chosen from set. For fixed U, g is 2-Lipschitz in ψ_r: normalized cross difference has trace norm≤||ψ_r−ψ_r'||_2, Ξ_T has trace-norm induced bound≤2 (T contraction and replacer-marginal contraction), projection and supremum preserve. Thus net extension costs 2η. Union over L^n branch ranges, r≤s≤K and nets has probability bounded by

    2L^n Σ_{r=1}^K Σ_{s=r}^K exp[2Kr ln(1+2/η)−c_1 D rη²].

Since Dη²≫K n and ln(1+2/η)=O(n), for all sufficiently large n bracket coefficient ≤−c_1 D rη²/2; then total ≤2L^n K² exp(−c_1 Dη²/2), superexponentially small. Combined good event, uniformly over branch V and all near-flat cross probes with r≤s, gives projected T-centered norm ≤2e^(−nΔ/2)+3η. For r>s take adjoint (T Hermiticity-preserving), or swap labels. This replaces the earlier net over arbitrary ψ at dimension K².

## 3. Restore full physical channel and remove output projection in cross bounds
For any normalized joint pure ψ_r,ψ_s supported on same V, put X=|ψ_r><ψ_s|. The CP missing map L_n applied to conjugated X satisfies

    ||(L_n Ad_U⊗id)(X)||_1 ≤ sqrt(t_r t_s) ≤ a,

where t_r,t_s are missing output masses of conjugated diagonal ψ_r,ψ_s. Proof: Stinespring contraction for trace-nonincreasing CP map sends pure unit vectors to subnormalized joint+environment vectors ξ_r,ξ_s; cross output is partial trace of rank-one |ξ_r><ξ_s|, whose trace norm product ||ξ_r||·||ξ_s||. Thus bound follows by partial-trace contraction, including rectangular reference via embedding. Comparator missing term L_n(I/D)⊗Tr_sys X has trace norm≤β_J because ||Tr_sys X||_1≤1. Hence replacing Ξ_T by full centered Ξ_M costs ≤a+β_J.

For T output cross Y=(T Ad_U⊗id)(X), let ξ_r,ξ_s be its Stinespring subnormalized vectors. Their physical output atypical masses are at most b by T≤_cp M_n and uniform section1. Then

    ||Y−PYP||_1 ≤||(I−P)Y||_1+||P Y(I−P)||_1
                ≤√b+√b=2√b,

by applying output projection to one vector side and bounding trace norm of corresponding rank-one cross plus partial trace. Comparator T(I/D)⊗Tr_sys X has projection difference norm≤2√β_out using gentle measurement for T(I/D) positive subnormalized, T(I/D)≤σ^⊗n, and reference factor norm≤1. Consequently full centered map cross norm for all flat r,s is bounded by

    ξ_n:=2e^(−nΔ/2)+3η+a+β_J+2√b+2√β_out,

which is exponentially small. Importantly the smoothing and output tails were controlled directly, not multiplied by √(K/s) from section2.

## 4. Arbitrary Schmidt spectra from dyadic blocks
Any pure joint probe ψ supported in V⊗arbitrary R has rank≤ℓ. Discard Schmidt eigenvalues below η²/ℓ (at most ℓ of them), total mass≤η², and renormalize retained vector ψ'. Trace distance between ψψ† and ψ'ψ'†≤η (pure-state fidelity exactly square-root retained mass). Group retained eigenvalues into dyadic bins whose ratios≤2; at most m=O(ln ℓ+ln 1/η+1)=O(n) nonempty bins, since eigenvalues≥η²/ℓ before normalization. Then

    ψ'=Σ_{b=1}^m √w_b ψ_b,

with w_b≥0 summing1 and each normalized ψ_b flat probe with its own Schmidt rank r_b, supported on an r_b-dimensional reference subspace. Reference isometry invariance and rectangular embeddings apply previous cross bound to all |ψ_b><ψ_c|, regardless of the arbitrary reference dimension. By triangle and Cauchy,

    ||(Ξ_M(U)⊗id)(ψ'ψ'†)||_1 ≤ ξ_n (Σ_b√w_b)^2 ≤ m ξ_n.

The full channel difference Ξ_M is a difference of two CPTP maps and hence trace-norm induced bound≤2 on joint Hermitian differences. Replacing ψ' by ψ costs≤4η in unhalved norm. Consequently all pure branch probes satisfy half trace error≤½ m ξ_n+2η, still exponential. Mixed branch probes by convexity and reference marginal linearity. Sum over positive Kraus word branches of arbitrary original input exactly as previous note, total branch trace1; uniformity over preunitary and reference follows, and full diamond bound. The only dimension condition was Dη²≫K n, equivalent to strict k<d already implied by entropy slack. This completes theorem.

## Scope / primary sources
Underlying fixed-probe decoupling, conditional entropies, Haar concentration, and dyadic decompositions are standard ingredients. Potential distinction is asymmetric rank-sensitive supremum bounding using right filtering of a fixed full branch Bell probe, avoiding the K²-net cost to upgrade fixed entropy slack to quenched diamond over all possible Kraus support branch probes. Novelty not established. Prior references in sibling notes: Dupuis et al. arXiv:1012.6044, Meckes Haar concentration Thm5.17, Horodecki–Shor–Ruskai quant-ph/0302031, Vattathode Prem et al. 2612.22373 random-Stinespring channel scope. No statement of general non-EB qubit noise: for d=2 and non-EB first noise, rank-limited k<d reduces to EB. Full dense global Haar operation, not local depth, is essential. No claim of practical implementation, field-defining score or external formal verification.
