# Exact reference-complete random product cutoff for every finite-dimensional noise channel (rank-deficient outputs included)


## Statement
Fix d>=2 and a CPTP map N:M_d→M_d that is neither unitary nor a replacer. Write B for its real linear action on traceless Hermitian operators with Hilbert–Schmidt inner product; put u=||B||_F²/(d²−1), so 0<u<1. Let Phi_t be the composition of t independent single-site layers N∘Ad U_j with independent Haar U_j∈U(d). Let J_t be its normalized Choi state and K_t=I/d⊗Phi_t(I/d). Then, with F the root fidelity,

    E[1−F(J_t,K_t)] = Θ_{N,d}(u^t).

Consequently, for n spatially independent such local circuits the reference-complete half-diamond error from the realized product-output replacer tends towards 0 or 1 on either side of t_n=log n/(−log u), with the same bounded-window-in-probability meaning as the preceding R72 product theorem. This includes channels with permanently singular outputs, for example channels whose total output support is proper, and channels whose individual pure outputs are always singular relative to the full output support. The replacement/unitary boundaries remain excluded from this formula.

## 1. Rank growth lemma
Choose Kraus operators K_a for N. Write R=span_a range(K_a)=supp N(I), D=dim R. D≥2 since D=1 forces a pure replacer. There exists an x with dim span_a{K_a x}≥2: otherwise the Stinespring isometric image consists entirely of product vectors (including each sum of vectors). Any linear subspace all of whose nonzero vectors are product has a fixed factor on one side. Indeed if two products have independent factors on both sides, their sum has Schmidt rank two; fixing the first vector forces every other product to share at least one factor with it. If there are products sharing only the left and only the right factor respectively, those two products have independent factors on both sides, contradiction. Fixed output factor gives pure replacer; fixed environment factor gives an isometry, unitary because the input/output dimensions both equal d. Both hypotheses excluded.

For a subspace S of dimension r define E(S)=span_a K_a S. Claim max_{dim S=r} dim E(S)≥min(D,r+1) for 1≤r<D, and max_{dim S=r} dim E(S)=D for r≥D. Start with a vector x_1 as above. If E(span{x_1,...,x_j}) is proper in R, the common inverse image of that subspace under all K_a is a proper linear subspace of C^d (otherwise it contains every Kraus range). Choose x_{j+1} outside it and outside the current input span; a finite union of proper linear subspaces cannot exhaust C^d. The output span gains at least one dimension. After reaching all of R, add any independent input vectors. This constructs a witness for each r. If S_0 is any fixed r-dimensional subspace, dim E(U S_0) is the rank of the matrix with columns K_a U x_j for a basis x_j of S_0. Some minor of the claimed rank is nonzero for some U, by the witness and unitary transitivity on the Grassmannian. Being real analytic on the connected compact manifold U(d), its squared modulus vanishes on a Haar-null set. Thus the claimed rank lower bound holds almost surely for Haar U. For a state rho supported precisely on S, supp N(U rho U†)=E(U S): positive weights on S yield the same range as the sum of K_a U rho U† K_a†. Hence one independent Haar noisy layer strictly increases rank by at least one whenever rank< D and reaches/preserves rank D whenever rank≥D, a.s. Every output has support in R. The full-rank-on-R property is therefore reached in L=D−1 layers from every nonzero state, including every pure state. Conditioning on each previous history justifies the a.s. assertions for the random sequence.

## 2. A uniform block good event
Let Q be the random CPTP composition of L noisy Haar layers, independent of the previous history. For any state sigma choose a top eigenvector v, then sigma≥|v><v|/d. Complete positivity gives Q(sigma)≥Q(|v><v|)/d. The distribution of Q(|v><v|) is independent of v because of the independent first Haar unitary. By the rank-growth lemma its least eigenvalue on R is positive a.s., so

    Pr[ lambda_min(Q(sigma)|_R) < δ | prior history ] ≤ p_δ,
    p_δ := Pr[lambda_min(Q(|v_0><v_0|)|_R) < d δ] → 0

as δ↓0 for any fixed unit vector v_0. The bound is uniform even when sigma is singular or history-dependent. Along the actual baseline sigma_t=Phi_t(I/d), sigma_0 is faithful on C^d and sigma_t is faithful on R a.s. for every t≥1 by the rank lemma (for t=1 this holds deterministically since U(I/d)U†=I/d). Both J_t and K_t are supported on C^d⊗R for t≥1. The rank-deficient case is treated inside this support, never by asserting false ambient invertibility.

## 3. Geometric recurrence
For reference-normalized states J,K with K positive definite on the considered joint support, Δ=J−K, let

    g_K(Δ)=⟨Δ,(L_K+R_K)^−1Δ⟩_HS
          = sup_{X=X†} (2Tr ΔX−2Tr KX²).

Any CPTP map C between the respective output support spaces (with the input reference left unchanged) gives g_{C(K)}(CΔ)≤g_K(Δ). Kadison–Schwarz for the unital adjoint C† gives C†(X²)≥(C†X)², and substitution into the variational formula proves the inequality. This statement applies to each random block; the restriction to the initial/final support defines a CPTP channel because final support contains every output of the block. The previous R72 note proves 1−F(J,K)≤g_K(Δ) by a Bures path and 1−F≥||Δ||_2²/8 by Fuchs–van de Graaf. The latter also holds for singular K; the former is applied within its support.

With F_0=I/√d and F_j traceless orthonormal Hermitian, A_t=matrix of Phi_t restricted to traceless Hermitians, Δ_t=(1/d)∑_{j≥1}F_j^T⊗Phi_t(F_j), and ||Δ_t||²_2=||A_t||_F²/d². The adjoint Haar representation on traceless Hermitians is irreducible so E||A_t||_F²=(d²−1)u^t exactly; u>0 since a channel sending every traceless Hermitian to zero is a replacer. The earlier average-purity argument gives u≤1, equality only for a unital pure-state-preserving channel which is unitary by the Stinespring classification above. Thus u<1. Every block has ||A_{t+L}||_F²≤||B||_op^{2L}||A_t||_F² deterministically, since each intervening adjoint unitary is orthogonal.

Choose δ>0 such that p_δ<u^L. On a block's good event, K_{t+L} has smallest eigenvalue at least δ/d on C^d⊗R; therefore

    g_{t+L} ≤ d/(2δ) ||Δ_{t+L}||_2² ≤ C ||A_t||_F²,
    C=||B||_op^{2L}/(2dδ).

On its bad event, g_{t+L}≤g_t by exact monotonicity. Taking conditional and total expectations,

    E g_{t+L} ≤ p_δ E g_t + C(d²−1)u^t.

At t=0, K_0=I/d², giving finite g_0. Iteration at t=kL yields E g_{kL}=O(u^{kL}) because p_δ/u^L<1. For arbitrary t=kL+r, 0≤r<L, exact stepwise monotonicity gives E g_t≤E g_{kL}=O(u^t), with an additional fixed factor u^{−(L−1)}. Lower bound via HS Δ gives E(1−F)≥(d²−1)/(8d²)u^t. Together these show the asserted Θ law and imply cutoff by the previous universal product Choi criterion. No spatial interaction has been introduced, and the result remains independent of the preprint's more general entangling logarithmic upper bound.

## Novelty and caveats
The rank-growth lemma and uniform finite-block regularization are the new proof step, removing the prior pure-output faithfulness limitation. Unitarity and channel-fidelity/Bures facts are known; existing project notes credit Wallman et al. (arXiv:1503.07865) for the unitarity parameter; Kastoryano–Reeb–Wolf (arXiv:1111.2123), Mele (Hexagon2612.03973v2), and Pei (Hexagon2612.05725) for related cutoff results. The present note does not independently settle historical priority, does not claim entangling sharp cutoff, and is not Lean formalized. The rank-growth argument is a maximum-rank generic Haar statement, not a statement for arbitrary finite unitary 2-designs.
