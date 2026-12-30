# All qubit CPTP noise: sharp ultraweak native-local entropy, Poisson, and Gaussian complete profiles

December 27. This note removes the unital and stochastic-fixed-fault restrictions from the preceding native-local theorems. Independent Haar or exact two-qubit unitary two-design gates, alternating full pair matchings on an even periodic n-qubit nearest-neighbor chain. After each layer independent homogeneous arbitrary single-qubit CPTP noise N_n applied to every site. Let J(N_n) be normalized Choi state, p_n=1−λ_max(J(N_n)), a_n=ln(1/p_n). Assume p_n>0 in the ultraweak regimes below. Noise orientation and nonunitality unrestricted; N_n may vary arbitrarily with n, even its closest unitary carrier may vary. Define
    d_min=inf_σ ½||Φ_{n,t}−R_σ||diamond,
    d_restart=½||Φ_{n,t}−R_(Φ_{n,t}(τ))||diamond,
    d_τ=½||Φ_{n,t}−R_τ||diamond.
All three converge in probability over gates to the following same limits:

1. If a_n/n→α∈(0,∞), nt p_n→λ∈(0,∞), and ln4/α noninteger, limit Pr[Pois(λ)<ln4/α]. At resonance α=ln4/k0, only lower Pr[Pois(λ)<k0] and upper Pr[Pois(λ)<=k0] in general.
2. If ln n=o(a_n), a_n=o(n), and t p_n a_n→c∈(0,∞), c≠ln4: limit1 below ln4, 0 above. Exact multiplicative cutoff depth ln4/S(J(N_n)) because S(J(N_n))=p_n(a_n+O(1)).
3. In regime2 additionally a_n/[n^(1/3)(ln n)^(2/3)]→∞; set K_*=n ln4/a_n. If nt p_n=K_*+x sqrt(K_*)+o(sqrt(K_*)), limit standard Gaussian CDF Φ_G(−x).

Moreover the actual restart state Φ_{n,t}(τ) tends to τ in half trace norm in probability. These are **all qubit CPTP maps** under superpolynomial/exponential weak-noise scaling, not just Pauli, unital, stochastic reset or amplitude damping. The theorem emphatically does not assert the same threshold at polynomially weak or fixed noise, nor arbitrary schedule, higher dimensions, correlated noise/gates, or resonance profiles. Native nearest-neighbor two-site gates, but enormous depth.

Proof reduces arbitrary near-unitary channel to rare moderately weak CPTP faults by a controlled Kraus amplification, then invokes the uniform extension of NONUNITAL_RARE_CPTP_FAULT_PROFILE.md proved in Section2 below. No assumption of a nontrivial identity component in the original channel's CP decomposition (would fail for extremal amplitude damping).

## 1. Amplify canonical jumps to a polynomially weak channel

Write p=p_n. Let K_0,K_1,...,K_r (r<=3) be orthogonal canonical Kraus operators obtained from normalized Choi eigenvectors, with normalized Hilbert-Schmidt inner product <A,B>=Tr A†B/2, so ||K_0||_2²=1−p and Σ_{i>0}||K_i||_2²=p, <K_0,K_i>=0. These are physical Kraus operators because normalized Choi vectorization uses normalized Bell. Trace preservation gives
    K_0† K_0=I−Q,  Q=Σ_{i>0} K_i†K_i>=0,
    Tr Q/2=p,     ||Q||op<=2p.
Since p→0, K_0 invertible eventually. Its polar decomposition is K_0=V sqrt(I−Q) with unitary V. Define N'=Ad_(V†) N_n, K_i'=V†K_i. Then K_0'=sqrt(I−Q) positive, and orthogonality preserved. In particular for i>0,
    <I,K_i'>=<I−K_0',K_i'>,
so
    Σ_{i>0}|Tr K_i'/2|² <= ||I−sqrt(I−Q)||_2² Σ_{i>0}||K_i'||_2²=O(p³)
by ||I−sqrt(I−Q)||op<=||Q||op=O(p). This kills coherent scalar jump traces without assuming original channel unital.

Choose δ=n^-3, A=δ/p. Because a=ln1/p≫ln n in all regimes, A→∞ and A>=1 eventually. Define CPTP fault map M_n by Kraus
    L_0=sqrt(I−A Q),
    L_i=sqrt(A) K_i' for i>0.
Indeed A Q<=2δ I<I, and Kraus effects sum I. Its total nonidentity-entanglement weight
    θ_n=1−<Φ_2|J(M_n)|Φ_2>
        =1−|Tr L_0/2|²−A Σ_{i>0}|Tr K_i'/2|²
        =δ+O(δ²),
uniformly arbitrary channel N_n. The equality follows from scalar Taylor functional calculus sqrt(I−A Q)=I−A Q/2+E_A, ||E_A||op=O(A²||Q||²)=O(δ²), so Tr L_0/2=1−δ/2+O(δ²); coherent jump trace term O(A p³)=O(δ p²) negligible. Constants absolute. Thus θ_n≥(1/2)n^-3 for large n.

Compare N' to stochastic rare-fault channel
    N_tilde=(1−1/A)Id+(1/A) M_n.
Their jump Kraus CP parts coincide exactly: (1/A)Σ_{i>0} L_i ρ L_i†=Σ K_i'ρK_i'†. Only the no-jump part differs. For any PSD Q with ||Q||<=1/2, let S_Q=sqrt(I−Q); its sandwich map obeys
    ||(ρ→S_Q ρ S_Q)−(ρ→ρ−(Qρ+ρQ)/2)||diamond <= C ||Q||op².
Proof expand S_Q=I−Q/2+E with ||E||<=C'||Q||², and each left/right multiplication map has complete trace norm at most product of op norms, so quadratic remainder uniformly bounded with arbitrary reference. For S_(A Q), same bound O(A²||Q||²), since A Q<=2δ I. Consequently averaging no-jump maps in N_tilde yields exactly same linear anticommutator term as N', with remainder O(A ||Q||²+||Q||²)=O(A p²)=O(δ p). Thus
    ||N'−N_tilde||diamond <= C δ p.                 (1)

In the full physical circuit N_n=Ad_V N' at every site after gates. Absorb deterministic V^{⊗n} into subsequent layer gates on their input wires; first layer unchanged and final V retained on output. This preserves full matching structure, independence, and exact two-design (each pair law right-multiplied by deterministic V⊗V). Final product unitary preserves τ and bijects comparator states. Compare the absorbed N' circuit to N_tilde circuit with the SAME modified gates: telescope nt individual one-qubit CPTP noise operations using diamond composition/tensor invariance to bound total diamond difference by nt C δ p. In stated regimes nt p is finite or O(n/a), hence nt δ p→0. This holds deterministically every gate realization, including worst reference probes. Pure-reset/fault model is now applicable with original rare fault probability p_orig=1/A=p/δ (still superpolynomially small) and effective p_eff=p_orig θ_n=p[1+O(δ)].

## 2. Uniform varying-fault version of preceding NONUNITAL_RARE_CPTP_FAULT_PROFILE

We justify explicitly extending that proof from fixed M to the present M_n, avoiding hidden dependence on its small θ_n. For any qubit M_n CPTP with θ_n>0, identity/traceless decomposition as in that note:
    M_n=F Id+θ_n T+cross(C),    F=1−θ_n,
where T CP with normalized Choi trace1 supported on traceless sector. Regardless θ_n, T†I,T(I)<=2I by normalized trace1 on qubit. Cross C=Σ overline(c_i) L_i (using L_i now the traceless parts, not amplified Kraus notation) satisfies universal op bound: for any unit vector x,
    ||C x||² <= (Σ|c_i|²)(Σ||L_i x||²)
              =F θ_n <x|T†I|x> <=2.
Thus the Hermitian components of C and T†I−I, T(I)−I have uniformly bounded norms, trace zero. No θ_n^-1 factor in one-copy matrix concentration or two-copy moment concentration: normalized T has trace1 Choi, HS<=1 and output op<=2.

Use original fault count cutoff k<=n^5, bin count B=n^12, equal bin length m=floor(t/B), remainder<B. In present regimes E K_orig=nt p_orig=(nt p)/δ=O(n^4), so Pr[K_orig>n^5]→0 by Markov (or binomial concentration). Conditional count k<=n^5, distinct-full-bin error <=2 k²/B+k B/t=o(1) uniformly. Each bin independent, all m superpolynomial. Choose one-copy tolerance ε_n=n^-7. Uniform bounded martingale secant proof from NONUNITAL_RARE_CPTP_FAULT_PROFILE Section2 gives per-bin failure ξ_n<=8nD exp(−c m ε_n²) with absolute c>0, and B ξ_n→0. Exact TP-corrected hat T construction and approximation of one original-fault bin by F Id+θ_n hat T cost <=7ε_n diamond each, uniformly M_n; k ε_n≤n^-2. Corrected map sends I<= (1+2ε_n)I; all good patterns have output τ+o(1) trace norm after k bins since (1+2ε_n)^{n^5}→1. Hence full surrogate and actual N_tilde output τ+o(1) as before.

For active Choi contraction, two-copy BHH argument uniform T (trace1 PSD Choi on traceless space), conditional mean<=μ0 I/q notation as preceding note, and bounded samples<=2R. Use Chernoff ε=1/n independent of tighter trace-fixing ε_n; same residue classes L_n=O(n²) and additive sample penalty O(n^5/m) R. Thus cap recursion
    R_j <= (1+O(1/n))/q + f R_(j−1),    f=O(n^5/m)=O(n^17/t),
with per-active-bin failure ζ_n+ξ_n, ζ_n=n L_n q exp(−4n²). Even n^5 bins' failure tends zero. The TP correction contributes <=2ε_n I/q, absorbed. Independence of gate law from pattern and conditional preceding Choi remains exact. No global good-event conditioning in upper; failures union per chosen pattern then averaged. Therefore whenever active count r satisfies ln(q f^r)→−∞ uniformly over a light range, corresponding active conditional channels have expected half diamond to Rτ→0 by CP upper order. We still have
    ln f<=−ln t+O(ln n),
which is the only exponent requirement of the three profiles.

Original counts and active labels are thinned by independent Bernoulli θ_n per original fault (weights of approximated bin mixture). Even θ_n variable, abstract effective count R∼Bin(nt,p_orig θ_n) exactly; discarding bad original patterns costs o(1) unconditionally. The heavy-rank CP support proof remains unchanged, because omitted correction loss <=2r ε_n<=2n^5 ε_n=o(1), and each active local traceless Kraus span dimension<=3. Thus low-active union rank <=(r_h+1)(3nt)^r_h, no dependence on original inactive fault count; inactive gates are exactly ideal. Actual N_tilde Choi marginal τ+o(1); comparator spectral trimming holds uniformly. Both bounds depend only on active fault count law, ln t, ln nt and O(r ln n) overhead, exactly as before. The constants 17 vs 9 in polynomial factor do not change asymptotic regimes since ln n=o(a), or Gaussian stronger condition.

## 3. Transfer of limiting scales and entropy

Since p_eff/p=1+O(n^-3), a_eff=a+O(n^-3). In exponential regimes, −ln p_eff/n and nt p_eff have identical limits α,λ. In subexponential regimes t p_eff a_eff→same c. For Gaussian scaling, nt p_eff−nt p=O(n^-3 nt p)=o(1) as nt p=O(n/a), and K_eff*=n ln4/a_eff differs from K_*=n ln4/a by O(n^-3 n/a²)=o(1); both sqrt K agree asymptotically. Thus same profile for N_tilde by uniform rare-fault proof and earlier binomial CLT. Deterministic o(1) full diamond through (1) transfers min-comparator and τ distance by triangle. It also transfers actual output marginal τ+o(1), hence actual-restart distance differs from τ distance by o(1). Final carrier unitary V^{⊗n} preserves all conclusions.

Normalized Choi eigenvalues are (1−p, remaining at most3 totaling p), so
    S(J(N_n))=h(p)+p H(remaining normalized weights)
             =p [ln(1/p)+O(1)]
uniformly arbitrary channel, proving exact multiplicative entropy coefficient ln4. In particular ordinary weak amplitude damping with strength γ_n has normalized Choi eigenvalues (1−γ_n/2, γ_n/2,0,0), hence p_n=γ_n/2 and cutoff t*=ln4 / h(γ_n/2) in the stated subexponential weak-noise regime. No need express AD as exact convex mixture with identity (impossible for nontrivial extremal AD), since amplification approximation suffices at these depths.

## 4. Prior comparison and limits

This theorem synthesizes earlier new bin conditional Choi-op contraction and nonunital one-copy averaging with a uniform polar-dominant-Kraus amplification. Prior BHH arXiv:1208.0692 supplies standard local second-moment gap; Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 measured-output white-noise approximation is direct related primary prior but not complete channel entropy profiles. Mele HexagonMath v2 https://hexagonmath.org/pdf/2612.03973v2 broad fixed/weak-noise complete-diamond mixing bound is different, not the sharp leading entropy coefficient here. Standard Kraus canonical form and norm approximation are credited as mathematical machinery; no historical-priority claim before external specialist/literature audit. This is NOT full joint threshold for all p_n; specifically fails to address p_n=n^-c or p_n~1/log n. Superpoly/exponential depth is essential to present bin proof.

AI-assisted mathematical research and writing.
