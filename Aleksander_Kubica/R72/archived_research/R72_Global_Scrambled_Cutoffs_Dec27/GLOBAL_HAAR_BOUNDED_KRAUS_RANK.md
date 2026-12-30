# Global Haar two-stage complete forgetting beyond entanglement-breaking channels
Private R72 continuation, 27 December 2026. A rank-limited Kraus decomposition controls the entire family of possible system-reference branch states. This generalizes the finite preparation method to some non-EB inputs/noise. Not a local-depth or general all-noise theorem; historical priority not established.

## Statement
Let A,M:M_d→M_d be fixed CPTP channels. Suppose A admits a finite Kraus decomposition with L operators each of matrix rank ≤k, where k²<d. No entanglement-breaking assumption is imposed; k>1 is permitted. Write σ=M(I/d), J_M normalized Choi. Assume strict entropy slack

    S(J_M)−S(σ)>ln k.

On n sites, choose arbitrary global preunitary V, then A^⊗n, independent global Haar U on D=d^n systems, then M^⊗n. Let Φ denote this channel. With probability tending to1,

    ½||Φ−R_{σ^⊗n}||diamond →0

uniformly over all inputs, passive quantum references and V. In fact an exponentially small error bound holds except a superexponentially small exceptional probability. This extends the earlier k=1 EB theorem to some non-EB first stages, and allows nonunital M.

If A=M is a nonreplacer satisfying both assumptions, this gives exact global macro-layer depth2 threshold: the prior explicit repetition-block argument gives one-layer min-replacer half-diamond→1 for every preunitary.

## 1. Fixed reference probe decoupling with finite entropy slack
For any pure joint state ψ_DR whose reference has dimension at most K=k^n, let ρ_R its marginal. (No condition on Schmidt eigenvalues.) Choose δ>0 with S(J_M)−S(σ)>ln k+2δ. As in the preceding EB note form typical normalized-Choi truncation 0≤J_typ≤J_M^⊗n, keeping eigenvalues exp[−n(S(J_M)±δ)] and missing trace β_J exponentially small. It defines CP trace-nonincreasing map T_n≤_cp M^⊗n and ||T_n||_F²=D²Tr J_typ²≤D² e^(−n(S(J_M)−δ)). Missing CP map contributes positive output on joint states even with reference; its expected trace under Haar conjugation is β_J because mean system marginal is I/D. Comparator trace loss also β_J.

Let Δ_0=ψ−I/D⊗ρ_R. Its system partial trace zero. Expand Δ_0=∑_{i≥1}F_i⊗R_i on traceless orthonormal Hermitian system basis, with Hermitian R_i; then ∑||R_i||²_2=||Δ_0||²_2=Tr ψ²−Tr ρ_R²/D≤1. The Haar adjoint action on real traceless Hermitians is irreducible; hence for any fixed map T and orthogonal basis,

    E_U O_U^T B_T^T B_T O_U = ||B_T||_F²/(D²−1) I.

Here B_T is the real linear action of T on traceless Hermitian INPUTS, with full output Hermitian basis allowed because T_n is trace-nonincreasing not necessarily TP. Irreducibility follows by complexifying to the adjoint representation of simple Lie algebra sl_D; the averaged selfadjoint real operator is scalar by invariant eigenspaces. Therefore

    E|| (T_n Ad_U⊗id)(Δ_0)||²_2
       = ||B_T||_F²/(D²−1) ||Δ_0||²_2
       ≤ [D²/(D²−1)] e^(−n(S(J_M)−δ))
       ≤ 2 e^(−n(S(J_M)−δ)).

The output typical projection P for σ^⊗n has rank≤e^{n(Sσ+δ)} and exponentially small missing mass β_out. Use P⊗I_R, rank≤K e^{n(Sσ+δ)}. Average tail mass of the truncated joint output≤β_out because T_n is CP-dominated by M_n and average system output is σ^⊗n; comparator T_n(I/D)⊗ρ_R likewise has tail≤β_out. Gentle measurement applies to these subnormalized positive states by scaling. Combining expected CP mass losses, gentle tails and rank-HS inequality yields a uniform fixed-probe bound

    E_U h_ψ(U) ≤ b_n := β_J+2√β_out + ½√[2 K e^(−n(S(J_M)−Sσ−2δ))],
    h_ψ(U)=½|| (M^⊗n Ad_U⊗id)(ψ)−σ^⊗n⊗ρ_R||_1.

This b_n decays exponentially exactly by stated entropy slack; no reference-rank factor multiplying the missing trace errors.

## 2. Uniform Haar concentration over all possible Kraus support probes
Each Kraus word of A^⊗n (L^n words) has range V_a within system C^D of dimension at most K. A subnormalized positive branch of an arbitrary input-reference state is supported in V_a⊗R, regardless of input. Pure joint probes in this space have Schmidt rank≤K; by reference isometry invariance, testing them with reference dimension K is sufficient even for initially larger reference. For each branch choose a Euclidean η-net of the pure joint unit sphere V_a⊗C^K, real dimension≤2K², cardinality≤(1+2/η)^{2K²} by volume packing. This construction is fixed independently of Haar U. Every pure state is within η Euclidean norm of a net vector (global phase irrelevant but no quotient needed).

For fixed ψ, f(U)=h_ψ(U) is 1-Lipschitz in unnormalized Hilbert–Schmidt matrix norm: difference ≤pure-state trace distance between (U⊗id)ψ and (U'⊗id)ψ, bounded by their Euclidean distance≤||U−U'||op≤||U−U'||_F. Tracing through M_n contracts. Mean-centered Haar U(D) concentration in this metric gives Pr[f(U)>Ef+η]≤2 exp(−c D η²), c absolute; this is the standard compact-group Lévy/log-Sobolev estimate (or SU(D) version, since f global-phase invariant). It is essential here to use unnormalized Hilbert-Schmidt metric, giving exponent D rather than assuming D². Union bound over L^n words and all net points yields exceptional probability

    ≤2 L^n (1+2/η)^(2K²) exp(−c D η²).

Choose η=e^(−α n) with 0<α<½(ln d−2 ln k). Then Dη² grows exponentially faster than K² n and n ln L, so exceptional probability tends to zero superexponentially in n. For fixed U, h_ψ(U) is 2-Lipschitz in ψ Euclidean metric: one unit comes from output pure-state trace distance and channel DPI, one from comparator reference-marginal trace distance and partial-trace DPI. Every pure branch probe therefore has h≤b_n+3η on the good event, by net extension, for any passive reference. Mixed branch states obey the same bound by convexity and linearity of comparator in the reference marginal. This avoids a false assumption of independence among Haar images or of uniform concentration over arbitrary D²-dimensional inputs; the finite collection of K-dimensional branch supports permits the explicit net.

## 3. Full channel diamond via Kraus branch mixing
For arbitrary initial joint state and preunitary V, after first noise A^⊗n the state is sum of positive subnormalized Kraus branches ω_a each supported in V_a⊗R; ∑_a Tr ω_a=1 and ∑_a (ω_a)_R=ρ_R by TP. On each nonzero branch, normalize and apply the uniform bound from section2 to second Haar + M_n. Multiply the bound by branch trace and sum triangle inequalities to obtain actual output half trace distance from σ^⊗n⊗ρ_R ≤b_n+3η. This bound holds simultaneously over all inputs and V; hence full diamond. Actual realized restart outputs also close to σ^⊗n, so max restart metric≤2(b_n+3η) as before.

## 4. Genuinely non-EB same-channel example
Take local dimension d=k m with k≥2, and local channel A=M=Tr_E(.)⊗|0><0|_E on factors C^k⊗C^m, preserving first subsystem completely and erasing second to a pure state. Kraus operators I_k⊗|0><j| each have rank k. It is not EB because it preserves a k-dimensional entanglement with an external reference; nonunital because output σ=I_k/k⊗pure. Its normalized Choi is maximally entangled state of k-dimensional input/output first factors times tracial m-dimensional input-reference and pure output second factor. Thus S(J)=ln m, S(σ)=ln k, and slack condition is m>k²; this also guarantees k²<d. E.g. k=2,m=5,d=10 yields exact macro-depth2 forgetting although one macro-layer preserves a full logical qubit per site. The subsystem-reset case after first noise is exactly the random Haar-Stinespring channel from logical dimension K to logical dimension K with environment dimension m^n, plus fixed erased outputs. Related random-channel threshold literature is directly relevant; do not claim the random-isometry phenomenon itself as new.

## Prior-credit hold
Dupuis–Berta–Wullschleger–Renner arXiv:1012.6044 one-shot decoupling provides general fixed-probe entropy criteria; the smoothing/second-moment argument here is an elementary specialization, not a novel decoupling theorem. Haar unitary concentration with Hilbert–Schmidt metrics follows from Meckes–Meckes group log-Sobolev estimate, e.g. Elizabeth Meckes, *Random Matrix Theory of the Classical Compact Groups* (2019), Thm5.17. Recent Vattathode Prem–Di Candia–Bisio–Jäntti arXiv:2612.22373 explicitly studies Haar-Stinespring random channel diamond behavior in environment regimes around d²; Nechita–Puchała–Pawela–Życzkowski arXiv:1612.00401 uses random matrices and diamond distance. The same-subsystem-reset example reduces exactly to such random channel ensemble; no historical novelty claim for it. Candidate generalization is rank-limited first CPTP map with arbitrary finite Kraus supports plus arbitrary second CPTP noise entropy criterion and quenched diamond over all branch inputs. Historical priority not established for general theorem either. No local elementary gate-depth, unrestricted non-EB qubit, arbitrary bath, or score escalation. No Lean verification or public disclosure.
