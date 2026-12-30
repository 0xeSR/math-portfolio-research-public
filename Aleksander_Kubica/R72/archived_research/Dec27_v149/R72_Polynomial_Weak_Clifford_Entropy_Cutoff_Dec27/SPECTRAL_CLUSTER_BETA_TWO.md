# Sharper polynomial weak Clifford entropy cutoff: p=o(n^-2)

This proof replaces the short-long time clustering and singleton-return estimate of PROOF_NOTE.md by an operator spectral-cluster expansion with summable gap weights at every interior gap. It extends exact leading entropy cutoff to
    p=p_n>0,  a=ln(1/p)=o(n),  n² p→0,
including polynomial p=n^-β for every fixed β>2. Same 1D periodic even alternating independent uniform two-qubit Clifford, independent binary Z faults after every layer on every site. If t p a→c∈(0,∞), c≠ln4, min over arbitrary replacement half diamond = actual restart half diamond→1 below ln4,0 above, in probability. No general Haar/ordinary β<=2 claim.

## 1. Spectral decomposition of all noiseless time gaps

Use PROOF_NOTE Section2's root-audited constant contraction per alternating period from BHH gap. Let q=4^n, Pauli label vector space ℓ2(F_2^{2n}) standard counting Euclidean norm. Let u=q^-1/2 1 uniform unit vector, and
    v=(δ_0−u/sqrt(q))/sqrt(1−1/q),
unit vector orthogonal to u. Noiseless label Markov operators fix u and v, as do their adjoints (each layer orthogonal pair heatbath projection). On u^perp, any stretch P_g of g consecutive layers (start parity arbitrary) has decomposition
    P_g=Q+E_g,   Q=|v><v|,
    Q E_g=E_g Q=0,     ||E_g||op <=κ^floor(g/2)
for absolute κ=sqrt(4/(4+γ))<1 by constant period contraction on common invariant complement. In particular H=Σ_{g>=1} κ^floor(g/2)<∞. No large global mixing-time cutoff needed.

For simultaneous distinct-site Z faults of count j≥1 at one time, define T_j as average label translation by Σ_(i in A) Z_i over all j-subsets A of sites. Translation on F_2 label space is orthogonal and self-adjoint (involution); T_j self-adjoint contraction and fixes u, preserves u^perp. Since any j-subset with j>0 nonzero translation and these labels distinct,
    <v,T_j v>=−1/(q−1),
    ||T_j v||² = [1/binom(n,j)−1/q]/[1−1/q] <=2/binom(n,j).
For j<=n−1, binom(n,j)>=n, so endpoint norm <=sqrt(2/n). These explicit identities handle same-layer fault-site distinctness exactly, not with overcounted baseline.

## 2. Collision for fixed time multiplicities

As before draw independent uniform k-subsets E,F of M=nt locations and let r=k−|E∩F|, difference S uniform 2r-subset conditional r. Work uniformly k<=k_max=o(n), so m=2r<=2k_max<n eventually. For a fixed sequence of distinct times h_1<...<h_l with positive multiplicities j_1+...+j_l=m, site subsets at each time independent uniform j_i-subsets, conditional on these multiplicities (uniform choice of S). Noiseless time gap g_i=h_(i+1)−h_i≥1 independent of sites and gates. Averaging gates and site choices for this fixed time profile, accumulated label transition product is B=T_(j_l) P_(g_(l−1)) ... T_(j_2)P_(g_1)T_(j_1). Initial/final state zero collision. Both u and its orthogonal complement invariant, so
    Pr[collision | profile] = <δ0,Bδ0> = 1/q + (1−1/q)<v,Bv>.
The 1/q term is exact for each valid profile, crucial when later summing weighted absolute deviations.

On u^perp expand all g gaps P_g=Q+E_g. Choosing Q at a gap separates adjacent times into different clusters; choosing E_g joins them in same cluster. Since Q=|v><v|, each expansion term factors into scalar cluster contributions. A singleton TIME NODE cluster (even if its multiplicity j>1) contributes exactly <v,T_j v>=−1/(q−1), absolute (q−1)^−1. A cluster of l_c>=2 time nodes with interior E gaps contributes at most
    (2/n) ∏_(interior g) κ^floor(g/2)
in absolute value: use ||T_j v||<=sqrt(2/n) at both endpoints (self-adjoint T_j), all interior translations norm<=1, E gap op bounds. Thus all interior gap lengths can be summed at constant H per gap, not just last gap. No assertion signs of expansion terms positive; we bound absolute deviations by their absolute weights.

## 3. Weighted count over valid difference sets

There are at most 3^(m−1) choices of a time-multiplicity composition j_1,...,j_l of m and a Q/E split among l−1 gaps, since Σ_l binom(m−1,l−1)2^(l−1)=3^(m−1). For each such choice let c_1 singleton-node clusters and c_2 clusters of >=2 nodes, c=c_1+c_2. Then c_1+2 c_2<=l<=m. Choose increasing cluster starts <=t^c/c! possibilities; sum over all interior positive E gaps independently with weights κ^floor(g/2), cost <=H^(l−c). Ignoring constraints on final times/order relative other cluster starts only overestimates absolute-weight count. For fixed time multiplicities, number of admissible site subsets =∏ binom(n,j_i)<=n^m. These counts multiply absolute bound on deviation after site/gate average; baseline already subtracted exactly on valid profiles. Divide by binom(M,m)>=M^m/(2 m!) uniformly m<=2k_max since m²/M→0 (t≫n in theorem).

Hence absolute-deviation contribution for fixed composition/split bounded by
    2 [m!/c!] t^(-(m−c)) H^(l−c) (2/n)^c_2 (q−1)^(-c_1).       (1)
We sum over all such patterns; factors 3^m,H^m and polynomial m choices absorbed into constants C^m. Need separate singleton cases to preserve asymptotic 1/q baseline.

## 4. No singleton cluster contribution

If c_1=0, c=c_2<=m/2=r. Apart from C^m overall, bound sum over c=1,...,r of
    [(2r)!/c!] t^(-(2r−c)) (2/n)^c.
Base c=r equals [(2r)!/r!] (2/(nt))^r. At c=r−j ratio to base <=[r n/(2t)]^j. If k_max n/t<=1/2, geometric sum <=2. Since (2r)!/r! <=(2r)^r and m=2r, entire contribution <=(C r/(nt))^r with absolute C. Unlike previous weighted short-cluster proof, no L² penalty because every interior E gap summable.

## 5. Singleton cluster contributions are o(1/q) uniformly

If c_1>=2, multiply (1) by q. Since q/(q−1)^c_1 <=2^m/q, (2/n)^c_2<=1 for n>=2, m!/c!<=m^(m−c), m/t<1, and H factors/composition count absorbed, total q-scaled contribution <=C^m/q ≤C^(2k_max)/q→0 uniformly k_max=o(n).

If c_1=1, c_2<=floor((m−1)/2)=r−1, hence c<=r and m−c>=r. Then q/(q−1)<=2; m!/c! factor and time penalty <=(m/t)^r (since m/t<1), n penalty<=1. Total q-scaled contribution <=C^m(m/t)^r=(C' m/t)^r. Since k_max/t→0, uniformly 1<=r<=k_max this is o(1); e.g. eventually C' 2k_max/t<1, and power r>=1 bounded by that ratio.

Combining Sections4–5, for each r>=1 conditional on difference-set size2r,
    Pr[collision | r] <= 1/q + η_n/q + (C r/M)^r,
with uniform η_n→0 under k_max=o(n), t≫n, k_max n/t<=1/2. Explicit η_n<=O(k_max/t)+C^(2k_max)/q after increasing C. No assumption of independent gate propagation paths or singleton support process; only spectral contraction and exact translation averages.

## 6. Overlaps and threshold

Overlap s=k−r probability bound <=binom(k,s)(2k/M)^s as in PROOF_NOTE (condition on E and union over s-subsets). For r=0 collision1, probability<= (2k/M)^k. Multiply non-singleton term and sum:
    Σ_{s=0}^{k−1} binom(k,s)(2k/M)^s (C(k−s)/M)^(k−s) <= (C'k/M)^k.
The 1/q+η_n/q term averages over r>=1 with total probability<=1. Thus uniformly 1<=k<=k_max,
    E_gates Σ_z μ_k(z)^2 <= 1/q + η_n/q + (C' k/M)^k.
Cauchy-Schwarz gives E TV(μ_k,U_q)^2 <=η_n/4 +(q/4)(C'k/M)^k.

In theorem t p a→c and n²p→0, choose typical k in [c_-n/a,c_+n/a], k_max=ceil(c_+n/a)=o(n). Then t≫n (since p a=o(1/n), e.g. p<=n^-2 and x ln1/x increasing for small x); k_max n/t=O(n² p)→0 and k/M=Θ(p). Hence if c>ln4 choose c_->ln4, log q(C'k/M)^k =n ln4−k a+O(k)≤−Ω(n) uniformly. Fault-count concentration and Markov give full diamond upper as before. Lower uses proper binomial support cardinality, unchanged: for k_h=c_+n/a with c<c_+<ln4, rank/support log ≤k_h a+O(k_h+ln n)=<n ln4−Ω(n), captures all true probability. τ comparator exact minimizer for fixed Clifford circuit, so uniform min. Exact leading threshold ln4/h(p). Critical window still not sharp at polynomial weak p, because O(k) entropy penalty may dominate Gaussian width; no β<=2 claim.

## 7. Prior and scope

BHH fixed-order gap arXiv:1208.0692 credited, local period contraction elementary detectability-style. New spectral gap expansion on rank-one invariant in uniform complement, simultaneous-time translation endpoints and entropy cluster combinatorics remove global mixing-time overhead and extend to p=o(n^-2). Direct weak noisy circuit measured-white-noise Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 and Mele Hexagon v2 broad complete upper relevant but not matching this leading entropy coefficient. Historical priority not established. No general Haar/non-Clifford or non-Pauli extension. AI-assisted mathematical research.
