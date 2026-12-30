# Sharp entropy cutoff for polynomially weak noise in native 1D random Clifford circuits

December 27. New mechanism beyond the superpolynomially weak bin-Choi proof: use exact Pauli fault-history collisions, exploit exponentially summable probability of local operator returning to singleton, and count short-time collision clusters with spatial last-site constraints. This recovers full Shannon entropy of sparse error locations, losing only O(1) entropy per fault rather than O(log n). This note proves polynomially weak regime p=n^-c for any fixed c>4, not all c, and presently Clifford gates + binary Pauli fault only. No non-Clifford or general CPTP extension asserted.

## Theorem

Even n qubits on periodic 1D nearest-neighbor ring, each layer a full alternating matching of independent uniform two-qubit Clifford gates. After each layer, on each site independently apply Pauli Z with probability p=p_n, identity otherwise. Let Φ_t be noisy averaged channel conditional on gates, τ=I/2^n. Assume
    a=ln(1/p)→∞,   a=o(n),   n^4 p→0.
If t p a→c∈(0,∞), c≠ln4, then in probability over gates
    inf_σ ½||Φ_t−R_σ||diamond
       =½||Φ_t−R_τ||diamond -> 1 if c<ln4, 0 if c>ln4.
Actual restart exactly τ by unitality. Thus exact leading entropy threshold t*=ln4/h(p), h binary entropy in natural units. In particular p=n^-β for any fixed β>4, depth t≈n^β ln4/(β ln n), genuinely polynomial depth and polynomially weak noise. Prior ultraweak theorem required ln1/p≫ln n. Current proof does not establish Gaussian critical window at polynomial p or sharp finite-width coefficient, because additive O(k) entropy loss may exceed count fluctuation width; no β<=4 claim.

## 1. Complete diamond = classical fault-label TV

For fixed Clifford circuit, identify n-qubit Pauli labels modulo phases with F_2^{2n}, size q=4^n. Each fault location (site i, layer j) inserts nonzero singleton Z_i after j-th gate layer; final net label f(E) equals XOR of each fault's individually propagated Pauli label. Thus Φ_t=Pauli_μ ∘ Ad_Uideal, μ distribution of f(E) with independent Bernoulli p at M=nt locations. Conditioned K=k binomial total faults, E uniform k-subset and induced μ_k, μ=Σ Pr[K=k] μ_k.

Pauli-channel half diamond to Rτ equals TV(μ,U_q), upper by triangle of unitary channels, lower by normalized Bell probe giving orthonormal Pauli-labeled Bell states. τ is exact minimizing replacer: after precompose by inverse ideal U, average simultaneous Pauli conjugation on input and output, fixes Pauli channel and sends every other comparator to τ; convexity and unitary invariance. No Choi-to-diamond loss. This standard identity also proved in earlier Clifford notes.

## 2. Improved global pointwise label mixing in O(n) layers

Credit BHH arXiv:1208.0692 Lemmas17–18 fixed second-moment path gap γ>0, extend to ring by adding positive edge term, same invariant space. Restrict to diagonal Pauli tensor span P_a⊗P_a, invariant under local 2-copy twirls P_e: fix local 00 or replace nonzero pair uniformly by any of15 nonzero labels. Uniform Clifford has same Markov action. Nullspace span all-zero vector and uniform nonzero label vector, so same gap γ on orthogonal complement.

We give elementary local alternating-product gap estimate (detectability-style), improving crude O(n²) mixing in previous notes. Let x in common complement, y=P_even x (product even edge projections), then sequentially apply all odd edge projections to y, commuting/disjoint, obtaining z=P_odd y. Denote intermediate y_j after j odd projections, squared losses D_j=||y_j−y_(j−1)||², sum Δ=||y||²−||z||². For each even edge e, its initial violation (I−P_e)y=0. Passing an odd projection P_o which commutes with P_e can only decrease the norm of violation, since (I−P_e)P_o=P_o(I−P_e). At a noncommuting odd edge o, triangle bounds new violation norm by old plus ||y_j−y_(j−1)||=sqrt(D_j). Only the two adjacent odd edges can fail to commute on ring (take n>=4). Therefore
    ||(I−P_e)z|| <= Σ_{o adjacent e} sqrt(D_o).
Squaring and summing over even e, using at most2 summands each and each odd adjacent at most2 even, gives Σ_even ||(I−P_e)z||²<=4Δ. Odd violations zero at z. Spectral gap on complement yields γ||z||²<=4(||y||²−||z||²), hence ||z||²<=4/(4+γ)||x||². Same reversed parity. This is elementary instance of standard detectability lemma, not a design novelty claim.

Thus any L=ceil(C n) consecutive alternating layers with large fixed C contract Euclidean operator norm on complement to <=q^-2. For every fixed nonzero initial Pauli label, after >=L layers each point probability differs from 1/(q−1) on nonzeros by <=q^-2, since initial delta minus uniform has Euclidean norm<=1. Zero stays zero. All future uses condition on arbitrary fixed nonzero input before fresh independent gate stretch. No global Clifford group mixing required.

## 3. Uniform summable local-singleton return bound

For noiseless independent Clifford layers, local support process (occupied iff Pauli label nonidentity) updates each pair independently: empty pair remains empty; active pair chooses left singleton probability1/5, right singleton1/5, both3/5. Couple two supports S⊆T using same independent heatbath choice at each active pair, empty stays empty; inclusion preserved layerwise. Therefore from arbitrary nonzero starting support, probability final support singleton is <=that starting from any initially occupied singleton (because both processes always nonempty). This also holds conditional on initial Pauli axes: uniform Clifford sends any nonzero pair uniformly.

For singleton start and g<=g0=floor(n/4) layers, its entire light cone fits on unwrapped ring, so exact two-front separation process on line applies. Before each layer let X>=0 be half separation of current front pair centers (X=0 if same pair). At X=0, active gate outputs singleton probability2/5 or both3/5, next shifted matching front centers same pair or separated2, giving X' 0 or1 with probs2/5,3/5. At X>=1, front gates distinct; each independent chooses its outer wire with prob4/5 (singleton outer or both), giving X' = X+1, X, X−1 with probs16/25,8/25,1/25. Interior support irrelevant since endpoints determine outer gates and next positions. Endpoint centers shift by ±1 per layer. Initial X=0. For f(x)=4^-x, at x>=1
    E[f(X')|X=x] / f(x)= (16/25)/4+8/25+4/25=16/25,
and at x=0 E f(X')=2/5+(3/5)/4=11/20<=16/25. Thus E f(X_g)<=(16/25)^g. If support singleton after g layers then next matching front centers coincide X_g=0; hence Pr[singleton]<=(16/25)^g. Light cone width <=2g+1<n for g<=g0, so no wrap interference, starting site and parity arbitrary.

For g>g0, condition on arbitrary support before final g0 layers (always nonempty), use monotonicity and same uniform bound. Define
    h(g)=(16/25)^min(g,g0), g>=0.
From ANY nonzero start, singleton probability after g fresh layers <=h(g). For g=0 h=1 trivial. Thus for L=O(n) above,
    H=Σ_{g=0}^L h(g) <= 1/(1−16/25)+L (16/25)^g0 <= H0
absolute constant for all sufficiently large n. This summability is crucial; merely coarse global mixing time would lose log n entropy per error.

## 4. Collision of two fault histories: long-gap good branch

Draw independent uniform k-subsets E,F of M=nt locations. Collision f(E)=f(F) iff f(S)=0 for S=E triangle F. Let r=k−|E∩F|, size S=2r. Conditional on r, S uniform 2r-subset by permutation symmetry. If r=0 collision certain; treated with overlap probability later. For r>=1 fix S. Sort events by nondecreasing time, ties increasing site. Process their accumulated Pauli label starting zero, insert each Z at its specified site/time (simultaneous distinct sites commute, can process ordered with no extra gate), propagate between events by fresh Clifford layers. Final collision zero equivalent accumulated label zero after last insertion because later gates invertible.

Cluster consecutive events whose time gap <=L; adjacent clusters separated by >L. Define good branch that at least one such long gap starts with accumulated label nonzero. Consider FIRST such gap; event selecting it and current label determined by gates through gap start only. Conditional on this history, gap gates independent and fresh, length >L. By Section2, resulting label each point probability <=β_q=1/(q−1)+q^-2. Future gates/injections at fixed S are affine bijections on Pauli vector space, independent of gap gates, so final zero probability <=β_q even after conditioning on all future gates. Sum over disjoint first-gap events to conclude
    Pr[collision AND good branch | S] <= β_q.
No multiplicative factor for number of long gaps. Remaining bad branch with collision means every cluster starts and ends at zero (all long gaps began zero, initial and final zero; zero propagates to zero). A singleton cluster cannot return to zero.

## 5. Weighted counting of short clusters

For fixed cluster of m>=2 events with gaps g_1,...,g_(m−1) in [0,L], and fixed first m−1 event sites, condition on all gates up to just after penultimate insertion, so accumulated label x determined. If x=0, final insertion cannot give zero. If x≠0, after last gap g=g_(m−1), sum over all POSSIBLE last sites i of probability that propagated x equals Z_i is <=h(g) by Section3 (distinct site restrictions/ordering may only reduce sum). This bound uniform history. It holds g=0 even when last events on same time layer, since no additional gates and h(0)=1. Therefore sum of cluster-return probabilities over all admissible m site choices <=n^(m−1) h(g). Summing last gap positions g∈[0,L] costs H<=H0 instead of L+1; other m−2 gaps unrestricted cost (L+1)^(m−2). First time fixed. Counting with relaxed constraints only overestimates weighted sum.

For S with 2r events and c clusters all sizes>=2, c<=r. Given fixed locations/times, probabilities of individual clusters' zero→zero events multiply because disjoint fresh gate intervals (long gaps from zero irrelevant); equivalently apply tower conditional on previous zero, bound as above. Choose cluster sizes composition, at most 2^(2r) possibilities overall; choose increasing distinct cluster first times at most t^c/c! (relax gaps to ignore ordering constraints between clusters once other times assigned, overcount). Summing products of weighted bounds gives total bad collision mass over location sets with c clusters <=
    2^(2r) (t^c/c!) n^(2r−c) (L+1)^(2r−2c) H^c.
This counts sorted distinct event lists (one per subset); relaxed choices may be nonordered/duplicate but only upper bound. Divide by binom(M,2r). For k<=n and M=nt superlarge (here p=o(n^-4), t~1/(p a)>>n³), (M)_(2r)>=M^(2r) exp(−C r²/M)>=M^(2r)/2 for large n uniformly, so binom(M,2r)>=M^(2r)/[2(2r)!]. Thus conditional r bad collision <=
    2*4^r Σ_{c=1}^r [(2r)!/c!] t^(-(2r−c)) n^-c (L+1)^(2r−2c) H^c.
Set j=r−c. Factor c=r term (2r)!/r! * [H/(nt)]^r. Ratio of j-th term to this base <=[r n (L+1)^2/(H t)]^j, since r!/(r−j)!<=r^j. If
    k n (L+1)^2/t <=1/2,
using H>=1, geometric sum<=2 uniformly r<=k. Hence for absolute C_1 (H0 constant),
    Pr[collision AND bad | r] <= (C_1 r/M)^r.
Indeed (2r)!/r!≤(2r)^r and 4^r factors absorbed (2, leading constants absorbed for r>=1). This is the recovered spatial/time entropy count: pair clusters cost order r/(nt), not L/t. Clusters of larger size controlled by ratio condition.

## 6. Overlaps and uniform conditional entropy hash bound

For overlap s=k−r, condition on E and union over s-subsets of it:
    Pr[|E∩F|=s] <= binom(k,s)(k)_s/(M)_s <= binom(k,s)(2k/M)^s
for k<=M/2 (s=0 bound1). For r=0 use probability <=(2k/M)^k. Good branch collision contribution averaged over all r>=1 <=β_q (conditional bound, probabilities sum <=1). Bad contribution for r>=1 multiply by Section5:
    Σ_{s=0}^{k−1} binom(k,s)(2k/M)^s (C_1(k−s)/M)^(k−s)
       <= [C_2 k/M]^k
after sum binomial coefficients ≤2^k, absorb constants, also r=0 term. Therefore uniformly k>=1, k<=n, k n (L+1)^2/t<=1/2,
    E_gates Σ_z μ_k(z)^2 <= β_q + (C_3 k/M)^k.       (1)
All probabilities over fault subsets independent gates. Cauchy-Schwarz to uniform gives
    E TV(μ_k,U_q)^2 <= (q/4)(E Σ μ_k²−1/q)
       <=O(1/q) + (q/4)(C_3 k/M)^k.                 (2)
No entropy factor O(k ln n), only constant per active fault after correct combinatorial k/M. This is a direct weighted collision estimate specialized to random local Clifford.

## 7. Deduce threshold at polynomial weak p

Assume t p a→c>0, a=o(n), n^4 p→0. Mean fault count μ=M p=(c+o(1)) n/a→∞, variance<=μ, so K/μ→1. Typical k in [c_- n/a,c_+ n/a] for any fixed c_-<c<c_+, and k<=n eventually. Since L=O(n),
    k n (L+1)^2/t <= O((n/a)n³/t)=O(n^4 p)→0,
so collision condition holds uniformly. Also k/M = Θ(p) there, hence
    ln[(q/4)(C_3 k/M)^k] = n ln4 − k a + O(k).
If c>ln4 choose c_->ln4; since k=O(n/a)=o(n), RHS≤−Ω(n), giving uniform small expected conditional TV by (2). True mixture TV expected <=atypical probability+max typical expected TV→0, Markov. This yields full diamond upper.

If c<ln4 choose c_+<ln4, k_h=floor(c_+ n/a). For every gate realization, union support of μ_k for k<=k_h has size <=Σ_{j<=k_h} binom(M,j) <=(k_h+1)(eM/k_h)^k_h (binomial coefficients increasing for k_h<M/2 and standard k!≥(k/e)^k). Its uniform mass log ratio <=−n ln4+k_h a+O(k_h+ln n)≤−Ω(n) because M/k_h=Θ(1/p). True μ mass >=Pr[K<=k_h]→1. Thus TV lower1 uniformly gates, and via comparator minimizer complete lower. This uses proper binomial entropy, not M^k crude support bound inappropriate here. h(p)=p[a+1+O(p)], so stated threshold exact leading.

## 8. Primary prior and limits

BHH arXiv:1208.0692 supplies fixed moment gap; elementary alternating contraction is standard detectability-lemma style. Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 measured-output weak noise white-noise and Pauli scrambling; Mele HexagonMath v2 https://hexagonmath.org/pdf/2612.03973v2 Prop E1 gives broad lattice complete-diamond depth O(1/p) for this ultra-small p, up to fixed-dimensional conversion of dissipation p; our candidate entropy threshold O(1/[p ln1/p]) has matching leading constant for this polynomial weak Clifford class. Prior random linear hash/coding literature relevant, not yet exhaustive novelty check. New mechanism is summable local-singleton return inside overlap-weighted time-cluster collision counting, combined with no-union first nonzero long-gap argument. No historical priority, non-Clifford, non-Pauli, β<=4 or ordinary near-1/log n claim.

AI-assisted mathematical research.
