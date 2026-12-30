# R72: dense local Haar logarithmic lower bound in full reference-complete minimum-replacer diamond

2026-12-27. Written proof pending audit. This is a native dense brickwork lower bound, not dense weak-noise upper or sharp coefficient. No priority claim.

## Theorem

Consider even N qubits on a periodic nearest-neighbor chain, with alternating two perfect matchings (even and odd bonds). Each layer consists of independent full U(4) Haar gates on its matching, then fixed single-qubit CPTP noise N_chan on every site. Suppose N_chan is not a replacement channel; it can be nonunital, including any fixed amplitude damping γ<1. Let Φ_t be t-layer realized channel. Write affine Bloch representation x→Bx+b and pick a row a∈{1,2,3} with β²=Σ_b B_ab²>0. Put c=β²/15∈(0,1). For any fixed ε>0 and t=t_N≥1 satisfying
    t ≤ (1−ε) ln N / (−ln c),
the minimum over all output density states ω of half diamond distance ||Φ_t−R_ω||diamond/2 tends to 1 in probability over gates. The comparator may be chosen after all circuit gates are known. In particular the same holds against actual restart comparator Φ_t(I/2^N). Thus native dense circuit complete forgetting cannot occur at o(log N) depth for any fixed nonreplacement qubit noise. Constant not claimed sharp.

The proof extends to higher-dimensional fixed bounded-growth local architectures with perfect matching layers and disjoint backward cone packing N/poly(t), since only light-cone volume and independent Haar pair twirls enter. The periodic 1D statement is explicit and sufficient.

## 1. Positive diagonal second-moment transfer for a single-site Pauli

Pauli strings P indexed by {0,1,2,3}^N form orthonormal basis for normalized Hilbert-Schmidt inner product 2^(-N)Tr(P†Q). Use Heisenberg backwards evolution of measured single-site Pauli P_i=σ_a on site i. Write coefficients O=Σ_P v_P P (real for Hermitian); initial coefficient deterministic one at P_i and zero elsewhere. Each backward layer first applies N_chan^†⊗N (noise adjoint), then conjugation by matching Haar gates adjoint. Note
    N_chan^†(I)=I,
    N_chan^†(σ_a)=b_a I+Σ_b B_ab σ_b.
This follows directly from trace duality of affine Bloch map.

For one full Haar U(4) conjugation, traceless Hermitian 15-dimensional Pauli subspace is invariant irreducible real orthogonal adjoint representation; its mean vanishes and second-moment matrix is
    E[O_{αβ} O_{γδ}]=δ_{αγ}δ_{βδ}/15
for traceless coordinates. One may derive using Haar two-copy twirl on traceless operators: twirl A⊗B proportional to F−I/4 with coefficient determined by Tr AB; or orthogonality of adjoint matrix entries. Identity coordinate fixed and no mixed identity/traceless expectation due zero mean. Thus on a perfect matching covering all sites, independent pair Haar twirls make full Pauli coefficient covariance exactly diagonal after averaging, for arbitrary deterministic input coefficient vector: if two different output strings differ on some pair, either one restricted string identity and other traceless (zero expectation), or both traceless distinct (Kronecker delta zero); summing all input coefficient pairs yields zero covariance. This remains true conditional on all later-in-forward-time gates and hence after averaging.

Inductively after j backward full layers, E v_P v_Q=0 for P≠Q (also true at j=0). As noise adjoint is deterministic linear map M on Pauli coefficients, intermediate diagonal second moments are
    E (Mv)_P² =Σ_Q M_{PQ}² E v_Q²,
nonnegative sum, even though intermediate covariance may become nondiagonal. Consider same target single-site P_i on its current matched pair. Given intermediate coefficients, Haar twirl variance for target string is ≥1/15 times sum of intermediate squared coefficients on all 15 traceless strings of that pair with identity elsewhere: on other pairs output identity selects input identity exactly. For each single-site σ_b at site i, intermediate variance includes from previous P_i coefficient B_ab² E v_{P_i}², with identities on other sites unchanged by noise. Hence after next backward layer
    E v_{P_i,new}² ≥ (β²/15) E v_{P_i,old}² = c E v_{P_i,old}².
This estimate uses no unital assumption; new identity coefficients from nonunital noise may contribute elsewhere but cannot cancel squared nonnegative terms. Iterating t independent layers yields E v_{P_i}²≥c^t.

Define δ_i=v_{P_i} after all t backward layers, equivalently half of the difference in expected output σ_a at i for initial local σ_a eigenstate + versus − at i and maximally mixed elsewhere. Indeed for input ρ_{i,b}=(I+bσ_a)/2 at i, elsewhere τ, expectation of backward observable is v_I+b v_{P_i}. Thus |δ_i|≤1. δ_i depends only on gates in the t-layer backward light cone of output site i, by unitality of noise adjoint and locality of gates. This is a channel-dependent transfer coefficient, not a claim of individual fixed Pauli trajectory in actual circuit.

## 2. Disjoint spatial cones amplify the transfer

Select deterministic output sites i_1,...,i_m with pairwise periodic distance >2t, e.g. packing m≥floor(N/(2t+2))−1 for t≪N. Each t-layer backward cone lies within radius t of its site. Thus all selected cones have disjoint site supports at every time and disjoint gate sets. The random δ_i across chosen sites are independent (under deterministic brickwork schedule), though distributions may vary by sublattice. Let S=Σ_i δ_i². Then
    E S ≥ m c^t,
    Var(S)=Σ Var(δ_i²) ≤Σ E δ_i^4 ≤ E S
because |δ_i|≤1. Under depth condition m c^t ≥ const N^ε/log N→∞. By Chebyshev, Pr(S<½ E S)≤4/E S→0. Hence S→∞ in probability.

## 3. A single complete-reference discrimination test uniform over all comparators

Construct a fixed classical-reference input state: choose independent uniform bits B_i∈{±1} for selected sites, store them in orthonormal reference register, prepare corresponding local σ_a eigenstates at those input sites and maximally mixed on every other site. Input state independent of realized gates; system marginal exactly τ_{2^N}. Measure output σ_a on every selected output site, giving X_i∈{±1}, and read reference B.

Conditional on reference bits, input is product. Backwards circuit locality implies the joint measured law of output X_i factorizes over disjoint backward cones: adjoint evolution of product of local output measurement projectors factors because at each backwards layer, all factors have mutually disjoint gate supports and local noise tensor product, with no gate intersecting two factors (else backward cones would intersect). Final expectation on product input factors. Each selected cone contains only its own selected input site, so conditional law of X_i depends only on B_i; hence pairs (B_i,X_i) independent under true channel. For each i, using δ_i definition,
    E[B_i X_i | realized gates]=δ_i.
Nonunital baseline v_I may be nonzero but cancels under uniform B_i.

For each realized circuit with S>0, test statistic T=Σ_i δ_i B_i X_i and accept actual channel if T>S/2. Under true channel, conditional on realized circuit, E T=S and Var(T)=Σ δ_i² Var(B_i X_i)≤S by independence. Thus failure probability≤4/S by Chebyshev. Under arbitrary replacer ω, reference B remains independent uniform and independent of output X (X may be arbitrarily correlated across sites and chosen depending on circuit). Condition on X, T has mean0 and variance Σ δ_i² X_i²=S by independent uniform B. Hence false acceptance probability≤4/S uniformly over ω. For each circuit measurement plus classical decision is valid joint output-reference effect (decision coefficients can use known circuit realization). Therefore trace distance for this same complete probe, uniformly arbitrary comparator, is≥1−8/S. This is a lower bound on half diamond for every comparator. Since S→∞ in probability, min-replacer half diamond→1. When S=0 nothing claimed on that circuit. The bound is independent of comparator even when ω optimized after knowing all gates.

## 4. Scope and primary comparison

This is dense nearest-neighbor Haar U(4), fixed arbitrary nonreplacement qubit noise and reference-complete minimum-replacer distance. Nonunital identity injection does not spoil the lower proof because twirling diagonalizes coefficient covariance with independent layers. Unlike a test against biased tracial output, uniform-reference bit statistic rejects any replacer comparator with correlated arbitrary output. No proof of matching O(log N) upper for dense arbitrary weak nonunital noise, or sharp coefficient; β²/15 path is a conservative lower. Strong positive log lower even if rank-deficient noise; exact replacement excluded because B=0. Circuit depth counted as every actual entangling/noise layer.

Go–Jeong–Oh–Lim arXiv:2612.34989v1 studies fixed circuit-independent input and measured-output TV upper, including logarithmic suffix approximation under assumptions (Theorem1, Corollary2). Our lower concerns quantum diamond over full complete probe and arbitrary comparator, not a contradiction to their measured forgetting. Pauli support moment Markov chains, light-cone factorization, and statistical testing amplification are established tools; no historical novelty claim without direct prior comparison. AI-assisted research and writing.
