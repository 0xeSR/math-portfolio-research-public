# Matching entropy cutoff and Gaussian critical window in the subexponentially weak regime

Same native-local Clifford/dephasing channel as PROOF_NOTE.md. Put a_n=ln(1/p_n), and assume
     ln n = o(a_n),     a_n=o(n).
Let t=t_n, M=nt, μ=Mp_n. Then:
(i) If t p_n a_n -> c∈(0,∞), c≠ln4, optimal replacement half diamond tends in probability to 1 for c<ln4 and 0 for c>ln4. Thus exact multiplicative cutoff depth ln4/(p_n ln(1/p_n)), equivalently ln4/h(p_n) with h binary entropy in nats.
(ii) Suppose additionally a_n/(n^(1/3)(ln n)^(2/3))→∞. Set K_*=n ln4/a_n. If μ=K_*+x sqrt(K_*)+o(sqrt(K_*)) for fixed real x, optimal replacement half diamond tends in probability to Φ_G(−x), standard Gaussian CDF. No assertion for the ordinary polynomially weak regime a_n=O(log n), or non-Clifford/non-Pauli. All depths here superpolynomial.

Proof uses the same pointwise mixing and Pauli comparator identity as PROOF_NOTE.md, now controlling cluster counting uniformly in growing fault number.

## 1. Uniform collision bound

Let k integer, 1<=k<=M/4, 2k<=M/2, 1<=L<t with L=ceil(C n²) as before. Write x=(L+1)/t∈(0,1). For independent uniform k-subsets E,F of M locations and r=k−|E∩F|, set s=k−r. Conditional on E, union over s-element subsets of E, giving
    Pr[r=k−s] <= C(k,s) (k)_s/(M)_s <= (2 k²/M)^s
(s=0 bound1). This uses M−s+1>=M/2; (a)_s denotes falling factorial. Conditional on r, symmetric difference is uniform among all 2r-location subsets.

For r>=1, count symmetric difference patterns with no singleton time cluster. Sort by event time, ties by site. Every such pattern has c<=r clusters, each size at least2. Number of compositions of 2r at most 2^(2r). For a composition with c clusters, choose cluster starts among M possibilities each, each non-start location within L layers of preceding event among at most n(2L+1) choices. This overcounts all valid sorted lists and hence all subsets. Divide by binom(M,2r)>= (M/2)^(2r)/(2r)!, valid 2r<=M/2. Since n(2L+1)/M<=2x, each composition probability <=2^(4r)*(2r)! x^(2r−c) <=2^(4r)*(2r)! x^r. Summing yields <=2^(6r)*(2r)! x^r. This bound may exceed1, harmless. (For a tighter coefficient one can separate factors; this conservative one suffices.)

Combine overlap and bad-cluster probabilities:
    Σ_{r=1}^k (2k²/M)^(k-r) 2^(6r)(2r)! x^r
    <= exp[C_0 k ln(k+1)] x^k,
because 1/M<=1/t<=x, each factorial <=(2k)^(2k), and there are <=k summands. Same-subset r=0 contribution <=(2k²/M)^k bounded in same expression by adjusting absolute C_0. Good singleton-cluster collision ≤β_q=1/(q−1)+q^-2 independently of k, exactly by conditioning on external gates/accumulated prefix/suffix as in prior note. NO assumption of joint independence of fault paths. Thus
    E TV(μ_k,U_q)^2 <= O(q^-1) + exp[ n ln4 - k ln t + k ln(L+1) + C_1 k ln(k+1) ].     (1)
All constants absolute; no fixed-k implicit factor. This provides uniform exponentially small upper whenever the displayed exponent tends to −∞.

## 2. Multiplicative cutoff

Under t p a -> c>0 we have μ=M p=(c+o(1)) n/a→∞ and ln t = a + ln(c+o(1)) − ln a = a+O(ln n). Also ln M=a+ln μ=a+O(ln n). Bernoulli fault count K has variance<=μ, so K/μ→1 in probability; e.g. choose constants c_-<c<c_+ so typical k in [c_- n/a,c_+ n/a] with probability→1. Since a≫ln n, for k in this range,
    k ln t = k a+o(n),    k ln(L+1)+C_1 k ln(k+1)=o(n).
If c>ln4 choose c_->ln4. By (1), uniformly in typical k, E TV(μ_k,U_q)^2≤exp(−Ω(n))+O(q^-1). Expected TV of the full mixture ≤atypical fault probability+max typical expected TV→0. Markov gives in-probability convergence.

If c<ln4 choose c_+<ln4 and k_+=floor(c_+ n/a). For every gate realization union of conditional supports k<=k_+ has cardinality <=(k_++1) M^k_+; uniform q-mass <=exp[k_+ a−n ln4+o(n)]→0. True mixture mass there ≥Pr[K<=k_+]→1. Hence TV→1 deterministically in the gate choices. The binary entropy h(p)=p(a+1+O(p)) has h/(pa)→1. This matches the entropy budget converse in multiplicative leading coefficient.

## 3. Gaussian critical window

Assume additionally a≫n^(1/3)(ln n)^(2/3), equivalently
    K_* ln n = o(a sqrt(K_*)),  K_*=n ln4/a→∞.
For fixed δ>0 let k_- = floor(K_*−δ sqrt(K_*)), k_+ = ceil(K_*+δ sqrt(K_*)). Both positive eventually. Since μ=K_*+x sqrt(K_*)+o(sqrt(K_*)), ln M=a+O(ln n), ln t=a+O(ln n). The uniformly sparse support union k<=k_- has uniform mass <=exp[−δ a sqrt(K_*)+O(K_* ln n)]→0. For every k∈[k_+,floor(2K_*)], (1) is bounded by O(q^-1)+exp[−δ a sqrt(K_*)+O(K_* ln n)]→0 uniformly. The probability K>2K_*→0.

Classical binomial CLT: independent Bernoulli variables with total variance μ(1−p)→∞ and each summand bounded by1 satisfy the Lindeberg condition (after variance normalization). Thus (K−μ)/sqrt(μ(1−p))⇒N(0,1). For the lower TV use sparse support mass Pr[K<=k_-]→Φ_G(−x−δ). For upper use mixture convexity, trivial TV≤1 for K<k_+, plus light typical uniform part from (1), and Markov for its nonnegative weighted contribution (expected→0). Then limsup in probability TV≤Φ_G(−x+δ). Let δ↓0 and continuity gives convergence in probability to Φ_G(−x). Boundedness also yields expected convergence.

## 4. Comparison and scope

Prior BHH arXiv:1208.0692 supplies fixed second-moment gap; Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 measured white-noise theorem is related but not a complete diamond entropy threshold. Mele-contributed HexagonMath v2 https://hexagonmath.org/pdf/2612.03973v2 broad weak-noise diamond estimates give O(p^-1 log n) sufficiency, not entropy-matching leading coefficient in this regime. This proof exploits exact Clifford fault-label linearity, independent sparse fault locations, and long intervening gate stretches; not applicable to fixed weak p or p=n^-c in general. Targeted novelty search remains limited, no priority claim.

AI-assisted mathematical research and writing.
