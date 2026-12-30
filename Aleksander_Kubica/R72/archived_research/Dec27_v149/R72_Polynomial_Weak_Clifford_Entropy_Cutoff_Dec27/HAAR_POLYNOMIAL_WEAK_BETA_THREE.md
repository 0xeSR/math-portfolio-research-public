# Exact polynomially weak entropy cutoff for genuine Haar/exact-design local circuits

December 27. This is a non-Clifford upgrade of SPECTRAL_CLUSTER_BETA_TWO.md. Exact relative-unitary covariance converts conditional Choi purity to the same Pauli-label collision transfer even for Haar gates. A short independent noisy prefix then upgrades Choi proximity to complete diamond via Uhlmann-aligned positive witness and one-fault-bin randomized operator smoothing. No Choi trace→diamond inference without prefix.

## Theorem

Even n qubits on periodic nearest-neighbor ring, alternating full matchings, independent Haar or arbitrary exact unitary two-design gates on each pair. Following each layer, independent homogeneous binary Pauli Z fault on each site with probability p=p_n, otherwise identity. Assume
    a=ln(1/p)=o(n),   n³ p→0.
If t p a→c∈(0,∞), c≠ln4, then both minimal replacement half diamond and half diamond to τ-replacer converge in probability to 1 for c<ln4, 0 for c>ln4. Actual restart exactly τ by unitality. Exact leading threshold ln4/h(p). In particular polynomially weak p=n^-β for every fixed β>3, native local gate depth asymptotic n^β ln4/(β ln n), not superpolynomial regime. No general weak nonunital or β<=3 claim. For Choi-only distance, proof gives same leading threshold under weaker n²p→0; completeness upgrade is stated only n³p→0.

## 1. Exact two-history Choi purity transfer for arbitrary exact designs

Fix t layers and two fault histories E,F of k location faults each, with fixed Pauli Z errors. Let U_{E,j},U_{F,j} denote respective cumulative physical unitaries through row j, including faults. Relative unitary V_j=U_{E,j} U_{F,j}† starts identity. Under ideal gate layer U, V→U V U†, then post-layer faults P_E,P_F (products local Zs in each history) transform V→P_E V P_F†. Normalized Choi overlap of two full path unitaries has squared magnitude
    |Tr(U_{F,t}† U_{E,t})/D|²=|Tr(V_t)/D|²,   D=2^n.
Expand V in Pauli orthonormal basis in normalized HS; the identity coefficient squared is this quantity.

For a Haar or exact 2-design gate on a pair, average operator-vector covariance |V><V| under adjoint representation. Pair operator space is direct sum trivial identity and irreducible traceless sector (complex matrices); Haar twirling kills cross blocks and averages each diagonal block to scalar identity. On a full matching of independent pair gates, product adjoint representation sectors indexed by identity/nonidentity per pair are multiplicity-free tensor products, so full-layer average covariance is diagonal in Pauli basis with equal diagonal entries within each active-pair sector. Exact 2-design suffices because covariance is polynomial degree2 in gate and conjugate. Conditional prior covariance need not diagonal, but each full layer twirl produces this diagonal form. Starting V=I already diagonal.

Consequently the vector of expected squared Pauli coefficients evolves at each ideal full layer by exactly the same label Markov heatbath as uniformly random Clifford: empty pair unchanged, nonzero pair becomes uniform over15 nonzero Pauli labels (coefficients squared redistributed). Multiplication by P_E left and P_F† right permutes Pauli basis up to unit-modulus phases; it preserves diagonal covariance and translates label by XOR of fault locations on that row. Common faults cancel in that label translation (they act by phase conjugation). Thus after all gates, expected squared identity coefficient is exactly the probability that the corresponding Clifford accumulated difference fault label is zero. This is an equality of ensemble second moments, NOT equality of realized physical unitary paths or channels.

Conditional k-fault averaged channel Λ_k has normalized Choi J_k mixture of pure unitary Choi vectors; its purity is average over independent uniform k-subsets E,F of squared overlaps. By equality just proved and SPECTRAL_CLUSTER_BETA_TWO.md,
    E_gates Tr J_k² <= 1/q + η_n/q + (Ck/M)^k,
where q=D², M=nℓ for suffix length ℓ, η_n→0 uniformly typical k=o(n) with k n/ℓ→0, exact designs same. Therefore
    E ||J_k−I/q||_1² <= q E Tr J_k²−1 <=η_n+q(Ck/M)^k.
For ℓ p a→c>ln4, choose typical fault k in [c_- n/a,c_+ n/a] with c_->ln4, k n/ℓ=O(n²p)→0 and k/M=Θ(p). RHS→0 uniformly. Fault-count concentration and convexity of trace norm yield E ||J_Λ−I/q||_1→0 for physical unconditioned suffix Λ. This proves normalized Choi closeness above entropy for n²p→0; NO direct diamond claim from it.

## 2. Uniform low-rank lower (any comparator)

For t p a→c<ln4, choose k_h=c_+n/a with c<c_+<ln4. Normalized Choi J of true channel has mass≥Pr[K<=k_h]→1 on projection Q spanning all at most k_h fault paths, rank r<=Σ_{j<=k_h}binom(nt,j) <=(k_h+1)(e nt/k_h)^k_h. Thus r/q→0 exponentially. This does not require orthogonal fault path vectors. True channel is unital, so output marginal of J exactly τ. For arbitrary comparator ω, choose g→∞ slowly with gr/q→0 and let P be output spectral projection onto eigenvalues of ω<=g/D. Complement rank<=D/g, hence true marginal tail<=1/g. Effect T=(P⊗I)Q(P⊗I) has true acceptance≥Pr[K<=k_h]−2/√g by gentle projection, comparator acceptance≤g r/q since (PωP)⊗τ<=gI/q. Uniform over ω, normalized Bell probe yields min half diamond→1 deterministically in gates. Same lower applies Choi trace to I/q.

## 3. Positive witness from suffix Choi, requiring independent prefix

Compare suffix Λ to Rτ. Purify maximally mixed input by normalized Bell. Common-environment Stinespring isometries V,W of Λ,Rτ, aligned on this single Bell purification by Uhlmann environment unitary, have purified overlap equal root fidelity F between J_Λ and I/q. Define
    M=(V−W)†(V−W),   0<=M<=4I.
Normalized trace Tr_τ M =2(1−F)<=||J_Λ−I/q||_1 by Fuchs–van de Graaf. For ANY input with arbitrary reference, purify further and compare same V,W: half trace distance of pure outputs≤Euclidean vector distance, partial trace contracts, hence squared half distance≤Tr ρ_S M. Thus for any prefix channel Π,
    ½||(Λ−Rτ)Π||diamond <= ||Π† M||op^(1/2).           (1)
This bound pointwise takes worst reference probe inside, so uniform. M depends only on suffix gate choices and independent of prefix. For measurability may choose canonical Choi square-root dilations and polar unitary alignment; alternatively conditional estimate below uniform every such M for fixed suffix with deterministic trace bound, so no joint choice needed.

By Section1, E_suffix Tr_τ M→0. Need show prefix random noise decreases operator norm of bounded M toward this small trace. Ordinary weak-noise hypercontractive prefix O(p^-1 log n) too long; use only a handful of actual rare fault histories and temporal averaging.

## 4. One-fault operator smoothing in a bin of m≫n² layers

Full second-moment BHH gap and local alternating projection proof of PROOF_NOTE Section2 apply on full representation, not only diagonal Pauli span. Thus fresh stretch length L=ceil(C n) suffices moment Euclidean op error<=q^-2 from global Haar twirl: each even projector constraint at final odd product loses at most two adjacent odd projections; same gap argument, independent of representation dimension. Hence for any fixed singleton Pauli P and such fresh random W,
    E Ad_(W P W†) <=_CP (1+δ) R0,
    R0=(qRτ−Id)/(q−1),    δ<=q^-1,
by rank-one traceless Choi twirl and op deviation<=HS q^-2; see earlier FULL_HAAR_ENTROPY_POISSON_GAUSSIAN.md Section1. Both forward/backward fresh stretch parity/orders same estimate. Applied to positive M', conditional mean <=μ I, μ=(1+δ)q/(q−1) Tr_τ M', because R0(M')=[q Tr_τ M' I−M']/(q−1). Conjugation by fixed prior prefix/suffix preserves this CP order.

For a bin of m layers with exactly one fault at fixed site but row r uniform 1..m, let W_r=U_m...U_(r+1) be ideal suffix after that row, V=U_m...U_1 ideal whole bin. Physical fault unitary W_r P W_r† V, so its adjoint conjugation on M' equals Ad_(V†)[Ad_(W_r P† W_r†)(M')]. The Pauli P†=P, common outer ideal unitary irrelevant to op norm. Thus averaged adjoint norm equals that of average X_r=Ad_(W_r P W_r†)(M'). Process r backwards in a fixed residue class mod L, discard first sample if its suffix shorter than L. Successive W_r=previous W times fresh independent L-layer product, so conditional mean of X_r <=μI as above (condition on already revealed later gates), with M' fixed independent of bin gates and positive≤4I. Each X_r PSD bounded4.

One-sided Chernoff: for θ=1/4, e^(θ X)<=I+(e−1)X/4 by scalar secant. Conditional mean mgf <=exp[(e−1) μ/4]I. Golden–Thompson iteration gives E Tr e^(Σ X/4)<=D exp[j(e−1)μ/4] for j retained samples. Markov yields
    Pr[|| (1/j)Σ X||op > 2μ + C_0 n/j] <= exp(−c n)
for absolute sufficiently large C_0, since e−1<2 and ln D=n ln2, threshold additional exponent −C_0 n/4. All nonnegative μ, no lower-tail estimate needed. Union L residues (and n sites if desired) leaves tiny fail. Each residue j>=floor(m/L)−1>=m/(2L) when m>=4L. Restore <=L discarded rows cost<=4L/m. Thus conditional expected norm of one-fault-bin averaged adjoint on M' bounded
    <= C Tr_τ M' + O(n L/m) + O(n L e^(−c n)).
For m≫n² (L=O(n)), additive→0 uniformly M' positive≤4I independent bin. Can also average site uniform by convexity; fixed site bound sufficient. This is genuinely complete operator smoothing via rare temporally randomized faults, not deterministic unitary mixing.

## 5. Short independent physical noisy prefix

Choose any sequence b_n→∞ with b_n a/n→0 and n³ p b_n³→0, possible since a=o(n), n³p→0; e.g. b=min[(n/a)^(1/2),(n³p)^(-1/6),n^(1/10)]. Let prefix T=ceil(b/(n p)), so expected count μ_pref=nTp=b+o(1), and T/t=O(b a/n)=o(1). Thus suffix ℓ=t−T obeys ℓ p a→c>ln4. Prefix has K actual Bernoulli faults with Pr[1<=K<=ceil(2b)]→1 (variance<=mean, zero probability≤e^-mean). Divide prefix into B=ceil(b^4) equal bins length m=floor(T/B), remainder <B. Conditional count k<=2b, fault locations uniform k-subset; collision of two in same bin or any in remainder probability <=2k²/B+kB/T=o(1) uniformly. Here m ~1/(n p b³) and m/n²→∞ by choice b. Also B/T=o(1/b) follows from m≫n² and b<=n^(1/10). No need polynomially many original bins, only b^4.

For a good bin pattern (k>=1, distinct full bins), condition on chosen bin indices and site of each fault. Fault rows independent uniform within their respective bins, by uniform subset count/product support. Select one occupied bin (e.g. latest), fix all other fault rows and all gate choices outside selected bin. Physical prefix outside selected bin is fixed unitary evolution including the other Pauli faults. In adjoint, evolution after selected bin conjugates M to M' positive bounded4, same normalized trace and independent of selected bin gates. Before selected bin's adjoint acts unitary preserving resulting op norm. Average selected fault row uniformly, apply Section4 conditional expected bound. This argument does not assume selected bin choice independent of its fault site; conditioning includes site and choice independent of gate draws. Other fault rows then averaged. Norm convexity allows the original noisy prefix adjoint (average over all histories) to be bounded by average of these conditional norm bounds, without exchanging supremum incorrectly. Bad patterns mass o(1) cost≤4.

Consequently conditional on any fixed suffix M,
    E_prefix ||Π_T† M||op <= C Tr_τ M + o(1)
with additive independent M. Since Π_T unital/TP, RτΠ_T=Rτ. Actual physical total channel Ψ=ΛΠ_T, and (1) gives
    E_gates ½||Ψ−Rτ||diamond <= sqrt(E ||Π_T†M||op)→0
by Jensen and Section1 suffix trace closeness. Markov gives in-probability complete upper. This uses independent prefix and suffix, all realized worst-case probes allowed, no direct normalized Choi conversion. Prefix length o(entropy threshold) essential and proved. Lower from Section2. Exact leading t*=ln4/h(p).

## 6. Prior and remaining limits

Prior BHH arXiv:1208.0692 for fixed-order gap, detectability-style projection estimate; standard Uhlmann and Golden–Thompson concentration. Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 measured white-noise (Theorems2/3) and Mele HexagonMath v2 broad complete weak-noise lattice upper Prop E1 relevant, not matching leading entropy coefficient in this regime. New deductions: exact relative-unitary covariance fault-history purity equality, spectral-cluster Choi entropy, and short rare-fault operator smoothing converting to full diamond. No historical priority claim; no arbitrary CPTP, β<=3 complete upper, non-full matching or correlated-gate extension. AI-assisted mathematical research.
