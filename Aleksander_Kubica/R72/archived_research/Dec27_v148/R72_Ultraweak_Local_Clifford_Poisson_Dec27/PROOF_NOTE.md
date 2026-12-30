# Exact joint ultraweak-noise complete-forgetting profile for native-local random Clifford circuits

Candidate theorem, December 27. Independent uniform two-qubit Clifford gates on alternating full pair matchings of an even periodic n-qubit chain. After every layer, independently on every site apply Pauli Z with probability p_n, identity otherwise. Let Φ_{n,t} be the resulting noisy averaged channel conditional on all gates. Assume
    -ln(p_n)/n -> α in (0,∞),    nt p_n -> λ in (0,∞).
Set q=4^n (number of Pauli labels), τ maximally mixed, and assume ln4/α is not an integer. Then, in probability over the gates,
    inf_σ (1/2)||Φ_{n,t}-R_σ||_diamond
      = (1/2)||Φ_{n,t}-R_τ||_diamond
      -> Pr[Pois(λ) < ln4/α].
In particular, α>ln4 yields e^-λ; when ln4/(j+1)<α<ln4/j, j>=1, the limit is exp(-λ) sum_{k=0}^j λ^k/k!. The threshold varies discretely with exponential noise scale, despite both noise and gate architecture remaining local. This is an ultraweak, exponentially long native gate DEPTH regime, not a logarithmic depth or arbitrary CPTP theorem. Exact resonance kα=ln4 addressed only as bounds below.

## 1. Pauli convolution and optimal comparator

For a fixed Clifford circuit let C_t be its noiseless total Clifford. Identify Pauli labels modulo phases with F_2^{2n}. A set E of Pauli Z faults at distinct site-time locations propagates to a final Pauli label f(E) by inserting faults, then evolving by the subsequent Clifford gates, equivalently summing their individually propagated labels mod 2. Hence Φ = P_μ Ad_{C_t}, where μ=f_*(independent Bernoulli locations), P_μ is Pauli conjugation mixture. R_τ is uniform Pauli mixture, and the half diamond distance equals TV(μ,U_q): upper by triangle over unitary channels, lower by maximally entangled probe giving orthonormal Bell states (precompose Ad_{C_t}^{-1}).

For any comparator R_σ, average over simultaneous Pauli conjugation on output and inverse conjugation on input after precomposing Ad_{C_t}^{-1}; this fixes P_μ, replaces σ by τ, and by convexity and unitary invariance cannot increase diamond distance. Thus τ minimizes the comparator exactly.

Let M=nt. Conditional on K faults, E is a uniform K-subset of M site-time locations. Write μ_k for induced distribution, so μ=sum_k Bin(M,p)_k μ_k. Since Mp->λ and p->0, weights converge to Poisson law. It remains to separate each FIXED k into sparse support (kα<ln4) vs uniform (kα>ln4).

## 2. Polynomial-time pointwise mixing of nonzero Pauli labels

We use the standard fixed second-moment spectral gap: Brandão–Harrow–Horodecki arXiv:1208.0692, Lemmas 17–18, https://arxiv.org/pdf/1208.0692 . On an open n-qubit path the Hamiltonian H=sum_{i=1}^{n-1}(I-P_i), where P_i is the two-copy Haar twirl in Hilbert-Schmidt representation, has positive absolute spectral gap γ for all sufficiently large n (fixed moment order 2, local dimension2; their finite base length has exactly the two global permutation invariants). Adding the ring edge only increases the quadratic form on the common orthogonal complement; the extra projection fixes both global invariants.

Restrict to diagonal Pauli-tensor span P_a⊗P_a (orthonormal in normalized HS). Each twirl P_i preserves this subspace and equals the orthogonal Markov projection that fixes 00 on the pair or replaces any other local pair label uniformly by one of 15 nonzero labels. Uniform Clifford exactly has this action because of transitivity on the nonidentity two-qubit Pauli labels. The global two-dimensional fixed space in this subspace is span of the all-zero indicator and uniform vector on nonzero labels (global swap proportional sum_a P_a⊗P_a). Same gap γ on their orthogonal complement.

Let P_e,P_o be products of the commuting pair projections in each layer. Each is itself an orthogonal projection. For x in global orthogonal complement, y=P_e x, z=P_o y, all even-edge energies vanish on y. Each odd-edge energy ||(I-P_i)y||² <=||y-z||² since range(P_o) subset range(P_i). Therefore γ||y||²<= (n/2)(||y||²-||z||²). Thus ||P_oP_e x||² <= (1-2γ/n)||x||² (and same reversed). Any L consecutive alternating layers, L=C n² for large enough absolute C, contract Euclidean norm on this complement to <=q^-2. Starting any nonzero label, subtract the uniform nonzero-label distribution (Euclidean norm<=1); hence each output point probability differs from 1/(q-1) by <=q^-2. Arbitrary starting matching parity, any number >=L, both forward and backward (reversal of independent uniform Cliffords). No assumption of mixing of the *whole Clifford group* is needed.

## 3. Collision bound for two independent k-subsets

Fix k>=1. Sample independent uniform k-subsets E,F of M locations. The collision f(E)=f(F) is equivalent to f(S)=0 for symmetric difference S=E triangle F. Write r=|S|/2, 0<=r<=k. For r<k,
    Pr[|E∩F|=k-r] <= C_k M^{-(k-r)}
by conditioning on E and counting the second subset. This bound holds r=k as well with factor1. Conditional on r, the 2r distinct locations in S are uniform among all subsets of that size (permutation symmetry of E,F). No fault event signs issue, as Pauli multiplication mod phases is addition in F_2.

For r>=1, sort S events by layer time (break ties by site index), and cluster consecutive events whenever their time gap is <=L. Distinct clusters have separating time gap >L, ensuring at least L intervening independent full gate layers. If a singleton cluster exists, condition on all gates outside the adjacent gap(s), and on all fault locations. For an interior singleton, let x be the accumulated label just after the event preceding the left gap; let y be the required label just before the next event after the right gap to produce ultimate net label zero, obtained by inversely propagating later fixed events. Both are fixed by outside gates. The state just before singleton addition is A x, where A is the left-gap Clifford transformation; singleton adds its fixed nonzero local label v. The state before the next event is B(Ax+v), where B is the right-gap transformation. A,B independent and each mixes every nonzero label pointwise as in Section 2. For y≠0, condition also on A; either Ax+v=0 (failure), or Pr[B(Ax+v)=y] <=1/(q-1)+q^-2. For y=0, collision requires Ax+v=0 because B invertible. If x=0 impossible, otherwise Pr[Ax=v] has same bound. Thus the conditional collision bound is
    β_q=1/(q-1)+q^-2.
For a singleton at first or last cluster the same proof uses only its one internal adjacent gap: initial x=0 and mix right if first; final target y=0 and mix left if last. There are at least two events when r>=1, so it cannot be both. Any extra gates at event times can be assigned consistently to the adjacent gap matrices; their products include >=L full independent layers and preserve the pointwise mixing bound, as doubly stochastic permutations.

Bad cluster event: no singleton, so there are at most r clusters. Count possible ordered distinct locations: for each cluster choose a first event in M possibilities; each additional event in that cluster can be chosen within L time of its predecessor, at most n(2L+1) locations. Number of possible cluster compositions bounded by a constant C_k. If c<=r clusters, count <=C_k M^c[n(2L+1)]^(2r-c). Since total ordered location lists normalized by (M)_{2r} and fixed k, probability <=C'_k ((L+1)/t)^(2r-c) <=C''_k((L+1)/t)^r for L+1<t, up to a constant depending only k. This coarse counting ignores ordering constraints only to upper bound. Thus, including overlaps,
    Pr[collision and no singleton, r>=1]
        <= sum_{r=1}^k C_k M^{-(k-r)} ((L+1)/t)^r
        <= C'_k ((L+1)/t)^k ,
where M=nt>=t; exact same subset r=0 has probability 1/binom(M,k)<=C_k/M^k and fits this bound. Consequently averaging over independent E,F and gates,
    E_gates sum_z μ_k(z)^2 <= β_q+C_k ((L+1)/t)^k.       (1)
Crucially the overlap-weighted bound handles events sharing locations, and singleton cluster test uses actual accumulated label (which can vanish) instead of assuming all separated errors independently uniform.

## 4. Uniform regime and sparse-support regime

Cauchy-Schwarz:
    E_gates TV(μ_k,U_q)^2
       <=(q/4)(E sum_z μ_k(z)^2 - 1/q)
       <= O(q^-1)+C_k q((L+1)/t)^k.
Since L=O(n²) and ln t/n->α, if kα>ln4 then RHS->0. Thus μ_k tends to uniform TV in probability and expectation. Conversely if kα<ln4, every realization has support cardinality at most binom(M,k)<=M^k=exp((kα+o(1))n), so its support has uniform mass tending to zero. This includes k=0 point mass.

Let j=floor(ln4/α), nonresonant. Union S_gates=supports μ_0,...,μ_j has uniform mass o(1), uniformly gates. TV(μ,U_q)>=μ(S_gates)-U_q(S_gates)>=Pr[K<=j]-o(1). For upper, split fixed k<=j trivial TV<=1, j<k<=J use (1), tail k>J trivial <=1. Let n->∞ first, J->∞ next; Poisson tail vanishes. This gives claimed exact limit in probability, and boundedness gives expectation convergence. No independence assumed between collision paths beyond separated gate blocks.

At resonance α=ln4/k0 integer k0>=1, exact limit not established in general. Same argument gives lower Pr[Pois(λ)<k0] and upper Pr[Pois(λ)<=k0]. If M^k0/q->0 then sparse-support lower includes critical term and exact larger limit. If q((L+1)/t)^k0->0 then collision upper includes critical term as uniform and exact smaller limit. Intermediate finite-density occupancy and temporal correlations remain open.

## 5. Scope and primary prior

The Pauli-channel diamond identity, standard local second-moment gap, and collision-to-TV inequality are prior/standard. Main candidate refinement is the overlap-weighted time-cluster collision estimate and resulting discrete Poisson full-channel profile. Dalzell–Hunter-Jones–Brandão arXiv:2111.14907, https://arxiv.org/abs/2111.14907, *Random quantum circuits transform local noise into global white noise*, proves weak-noise measured-output white-noise approximation using linear XEB and second moments. It is directly relevant prior for α>ln4 white-noise intuition, but the present statement is quenched complete diamond, exact local Clifford and discrete multi-error threshold when α<ln4. Mele HexagonMath v2 https://hexagonmath.org/pdf/2612.03973v2 Theorem1 gives broad O(p^-1 log n) forgetting, not this exponential weak-noise finite-error Poisson profile. Need further priority review before claiming novelty. Targeted searches located no exact same full-channel multi-error Poisson profile. No general Haar/non-Pauli/ordinary polylog-depth theorem claimed.

AI-assisted mathematical research and writing.
