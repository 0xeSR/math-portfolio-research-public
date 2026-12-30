# Exact ultraweak one-fault complete profile for local Haar and exact two-design circuits

Candidate extension beyond Clifford. Let n even, periodic 1D alternating full matchings, with all two-qubit gates independently drawn from Haar or arbitrary exact two-design laws. After each layer each site has independent Pauli noise of total nonidentity probability p_n, conditional X/Y/Z law homogeneous (can vary with n). Assume
    -ln p_n/n -> α > ln4 (finite),     nt p_n -> λ∈(0,∞).
For the noisy channel Φ conditional on the gates,
    inf_σ ½||Φ−R_σ||_diamond -> exp(−λ),
    ½||Φ−R_τ||_diamond -> exp(−λ)
in probability. In fact, stronger actual approximation to a white-noise *channel* holds:
    ½||Φ−[(1−p_n)^(nt) Ad_{U_t...U_1}+(1−(1−p_n)^(nt))R_τ]||_diamond ->0.
Here τ=I/2^n, output under actual restart exactly τ by unitality. This is not a measured-output-only approximation. Ultraweak exponentially long native gate depth and Pauli faults essential to this proof; α<=ln4 non-Clifford threshold remains open.

## 1. Mixing rank-one Choi vectors in traceless sector

Let D=2^n, q=D². Identify normalized Choi vector |A>=(A tensor I)|Φ_D> for operators A, inner product Tr(A†B)/D. Traceless operator space H0 has dimension q−1 and orthogonal projector Π0, orthogonal to |I>. For any fixed single-site Pauli P, a Haar unitary W on n qubits satisfies
    E |W† P W><W† P W| = Π0/(q−1),
by irreducibility of the adjoint representation on complex traceless matrices (equivalently the elementary two-copy Haar twirl); |P> is unit norm because unitary.

A stretch of L=ceil(C n²) alternating independent full pair layers achieves the uniform bound
    || E |W† P W><W† P W| − Π0/(q−1) ||op <= q^-2.       (1)
Proof: use BHH arXiv:1208.0692 Lemmas17–18 (fixed second-moment gap γ>0 on path, extend to ring), and alternating projection argument of PROOF_NOTE.md Section2 but now on the FULL second-moment representation, rather than its diagonal Pauli subspace. Each pair design gives the exact Haar moment orthogonal projector. For y after one matching and z after the other, gap implies γ||y||² <= (n/2)(||y||²−||z||²) in orthogonal complement of common global invariant subspace, so each two-layer period contracts Euclidean norm by at most sqrt(1−2γ/n). The superoperator on vectorized Choi projector from W-conjugation of P is exactly this two-copy moment representation after permuting tensor factors (and conjugate/inverse choices reverse the order, same estimate). Vectorization takes Hilbert-Schmidt norm to Euclidean norm; initial rank-one Choi projector has HS norm1, subtracting Haar twirl reduces it. Thus after >=L layers HS deviation ≤q^-2, implying op bound. This is uniform even if each local gate law differs but is exact two-design. No whole-unitary Haar distribution approximation asserted.

## 2. Matrix Chernoff for one correlated prefix walk

Consider any fixed interval of consecutive layers a,...,b, length m. Write V_r=U_r...U_a. For a fixed site and fixed nonidentity Pauli P there, the Choi projectors
    X_r=|V_r† P V_r><V_r† P V_r|
are positive rank-one projectors on H0, strongly correlated across nearby r. Sample only rows in a fixed residue class mod L, discarding the first sample if it has fewer than L preceding interval layers. Successive chosen prefixes differ by L fresh independent gate layers. Conditional on the history through the preceding chosen row, (1) applies to the fresh stretch; conjugation by preceding prefix preserves H0 and Π0. Thus
    (1−δ)/(q−1) I_H0 <= E[X_r|history] <= (1+δ)/(q−1) I_H0,
with δ=(q−1)q^-2 <=q^-1. The first retained sample satisfies this too by at least L fresh layers after interval start. Discarded samples only affect the final average by at most L/m in trace weight.

Here is a direct conditional matrix Chernoff proof, avoiding dependence assumptions. Write h=q−1, S_j=sum of j retained projectors. For θ>0, since exp(θX)=I+(exp θ−1)X,
    E[e^(θX_j)|past] <= exp[(exp θ−1)(1+δ)/h] I.
For θ<0 the same inequality uses (1−δ) because exp θ−1<0. Golden–Thompson applied to θS_(j−1), θX_j gives
    E Tr e^(θS_j) <= exp[(exp θ−1)(1+sign(θ)δ)/h] E Tr e^(θS_(j−1)).
Iteration bounds this by h exp[j(exp θ−1)(1+sign θ δ)/h]. For ε∈(0,1) with δ<=ε/4, choose θ=ε/4 to bound upper eigenvalue event λ_max(S_j)>(1+ε)j/h: since exp θ−1<=θ+θ² for 0<=θ<=1/4, the exponent after Markov is <=−c ε² j/h with absolute c>0. For lower eigenvalue λ_min(S_j)<(1−ε)j/h choose θ=−ε/4, exp θ−1<=θ+θ² and same bound. For example c=1/16 works after inserting δ<=ε/4. Hence with failure <=2h exp(−c ε² j/h),
    (1−ε) Π0/h <= S_j/j <= (1+ε) Π0/h.               (2)
All matrices here restricted to H0; zero on |I> outside it.

Averaging over retained residue classes preserves (2), weighted by sample counts. Let R_0 be uniform conjugation by the q−1 nonidentity n-qubit Paulis, Choi Π0/h. Choi lower inequality (1−ε)J_R0 <= J_avg implies avg channel = (1−ε)R_0+ε Ψ where Ψ CPTP: Choi difference CP and trace preservation of each original channel ensures the rescaled difference trace preserving. Thus half diamond(avg,R_0)<=ε. Also half diamond(R_0,R_τ)=1/q by Pauli mixture and Bell basis identity. Restoring discarded rows affects half diamond at most L/m because channels are convex mixtures. Consequently for each such interval and site/Pauli, except on failures of retained residue classes,
    ½|| (1/m)Σ_r Ad_{V_r† P V_r} − R_τ ||diamond <= ε+1/q+L/m.      (3)

## 3. Uniformity over all long intervals

Fix β strictly between ln4 and α, m_0=ceil(exp(β n)), ε=1/n. Since ln t/n->α from nt p_n->λ, eventually t>m_0. For m>=m_0, every residue class has at least floor(m/L)−1 retained samples. The failure probability per class in (2) is <=2q exp(−c ε² [floor(m_0/L)−1]/q). This quantity decays doubly exponentially in n because β>ln4. Union over all <=t² intervals, n sites, 3 Pauli choices, and L residues still tends to zero (log t=O(n), other factors polynomial or exp O(n)). On a common good gate event, (3) holds simultaneously for ALL interval choices of length >=m_0, with RHS ε+1/q+L/m_0=o(1). No conditioning on possible circuit-dependent interval choice changes this pointwise result.

It also holds for uniform site and arbitrary conditional Pauli mark, by convexity. Within an interval [a,b], the actual unitary with one inserted P after row r is V_b V_r† P V_r. Therefore its interval-averaged channel is Ad_{V_b} composed with the average in (3); postcompose by unitary preserves distance to R_τ. This observation handles arbitrary fixed unitary factors before/after interval.

## 4. Every positive fixed fault count loses complete memory

Given exactly k>=1 faults in M=nt locations, sample first k−1 distinct uniform locations, then final location uniformly among remaining M−k+1. This yields uniform k-subset (ordering randomized), and independent Pauli marks for each location. Condition on first k−1 locations and their marks, and on a good gate realization from Section3. Remove all rows containing these fixed faults (at most k−1 rows); they split remaining rows into <=k fault-free intervals. The additional location in any interval is uniform over all sites and rows inside it, because none of the fixed locations lies there. The total conditional probability of crossing a removed row or falling in any interval shorter than m_0 is at most
    n[(k−1)+k m_0]/(nt−k+1) ->0
for each fixed k since m_0/t→0. In each long interval, before/after evolution with the other fixed faults consists exclusively of fixed unitary conjugations, under which R_τ is invariant on both sides. Section3 gives o(1) half diamond for the average over the additional fault inside this interval; removed/short rows contribute at most their probability. Thus conditional k-fault channel tends to R_τ in half diamond, uniformly all first k−1 locations and marks. Convexity yields same unconditional given count k. No independence of channels for different error histories assumed.

Count K is binomial(M,p_n) converging to Pois(λ). K=0 channel exactly Ad_{U_t...U_1}, weight P0=(1−p_n)^M. For fixed finite cutoff J, every 1<=k<=J conditional channel has o(1) half diamond error from R_τ on good gate event; tail K>J cost <=Pr[K>J], arbitrarily small after J large. Triangle gives stronger white-noise channel approximation stated at top.

For any comparator ω, use normalized Bell probe, with ideal output |U_t...U_1> as test projection. True output acceptance >=P0 exactly because no-fault positive mixture component. Comparator Choi ω tensor τ has overlap 1/q with any unitary Choi vector: (1/D²)Tr(U†ωU)=1/q. Hence uniformly over all comparators half diamond>=P0−1/q→e^-λ. For τ comparator upper follows white-noise channel approximation and half diamond(Ad_U,R_τ)<=1. Both limits result.

## 5. Scope and prior comparison

Direct primary prior Dalzell–Hunter-Jones–Brandão https://arxiv.org/abs/2111.14907 proves weak-noise local random circuit white-noise approximation for computational-basis measured distributions, including periodic nearest-neighbor architecture. It explicitly credits same ballistic Pauli scrambling intuition. This theorem is a much narrower exponentially small p and exponentially deep regime but stronger conclusion in that regime: complete diamond norm channel approximation for worst reference-entangled and realization-dependent probe. BHH https://arxiv.org/abs/1208.0692 supplies standard local 2-design gap. Matrix Chernoff and Choi CP domination are established general machinery; the proof above uses only elementary Golden–Thompson conditional mgf and explicit interval union. No historical-priority assertion before independent source review. Clifford entropy profile at α<ln4 and subexponential weak p from preceding notes does NOT follow here.

AI-assisted mathematical research and writing.
