# Native monitored Haar throughout subcritical open-bond regime: operational entropy-rate criterion, exact Hartley and one-wire bridge exponents

**Sai Suhas Rangineeni**

Written mathematical proof, independent internal audit PASS. No full Lean formalization, external novelty assurance, exact von Neumann temporal exponent throughout this regime, or positive-phase lifetime claim.

Same ordinary iid alternating nearest-neighbor Haar U(d²) brickwork, independent rank-one recorded site monitors p, actual complete gate/mask/outcome record, fixed finite d≥2, initial π physical purified by product reference EPRs. Individual matching layers T and entropies in nats. Fix **any 0<q=1−p<1/2** (all subcritical open-wire bond percolation), with constants allowed to depend on fixed q,d. Prior high-monitoring renewal proved exact entropy temporal root only for sufficiently small q; do not extend that analytic root without proof. Here we extend the operational criterion and obtain exact classical Hartley and weighted single-wire bridge temporal exponents on the full open-bond subcritical interval.

## 1. Exact statements

Let h_{T,a} be the thermodynamic-first mean normalized posterior Rényi entropy per physical site, a∈[0,∞]. It exists for fixed finite T in this regime. Write h_T=h_{T,1}. There are constants c,C>0 and 0<u≤v<1, independent T, such that

 c u^T ≤ h_T ≤ C v^T.

In particular define r_−=liminf_T h_T^(1/T), r_+=limsup_T h_T^(1/T), with 0<r_−≤r_+<1. For every a≥1 incl min entropy, both temporal liminf and limsup agree with those of von Neumann; in fact

 ln h_{T,a} = ln h_T + o(T) as T→∞.

We do **not** prove r_−=r_+ for h_T at arbitrary q<1/2. At every time sequence 1≤T_L≤C_0 ln L with T_L→∞, define H_L=L h_{T_L}. Then:

- Actual maximally mixed mean entropy Eπ S_1(T_L)=(1+o(1))H_L, and Eπ S_∞(T_L)=H_L·L^{o(1)}. These are uniform finite-size comparisons along the sequence, not exchange of temporal/spatial limits.
- Whenever H_L≥L^ε for a fixed ε>0, there exist deterministic initial isometric encoders and record-conditioned terminal decoders with vanishing diamond error and ln K_L≥H_L L^{−o(1)}. Conversely all arbitrary CPTP encoders and terminal decoders with entanglement fidelity→1 and no quantum bypass satisfy (1−o(1))ln K_L≤(1+o(1))H_L+o(1). Thus the logarithmic-in-L logical-size exponent is exactly that of H_L, even along subsequences on which h_T temporal root differs.
- Whenever H_L→0, the uniform strong upper bound entanglement fidelity f≤1/K_L+√[(1+o(1))H_L] holds, including fixed K≥2. This holds without assuming positive/negative polynomial rate, since the truncation error can be made relatively small for any T=O(ln L) by the positive lower exponential h_T.
- In particular at T=⌊c ln L⌋, if 1+c ln r_−>0, then achievable ln K≥L^{1+c ln r_−−o(1)}, and any reliable sequence has ln K≤L^{1+c ln r_++o(1)}. If 1+c ln r_+<0, no even fixed qubit survives reliably. When a common temporal root exists (proved for small q by prior renewal), these match. No claim in unresolved gaps or critical window.

There is an exact scalar limit for Hartley a=0, throughout this interval: let b_n=P_q(fixed top gate connected by open wires to some bottom row gate across n interlayer interfaces, restricted to that n-depth strip, infinite spatial line). Then

 r_H(q)=lim_{n→∞} b_n^(1/n)=sup_{n≥1} b_n^(1/n)∈(0,1)

exists, and lim_T h_{T,0}^(1/T)=r_H(q), independent of d≥2.

There is also an exact positive weighted bridge exponent r_B(d,q) for all q<1/2, defined by complete scalar mass of connected single boundary input/output slabs (not requiring clean endpoints or irreducible barriers), with

 2[d/(d+1)] q p² ≤ r_B(d,q) ≤ r_− ≤ r_+ ≤ r_H(q)<1.

The bridge limit uses supermultiplicativity with exact Haar rank-two slab scalar and overlapping closed mask incidence weights. It does **not** assume general wide components are bridge-like. Matching r_B=r_−=r_+ remains a genuine unanswered quantum question beyond the already proved small-q renewal neighborhood. No positive-phase extrapolation, since q<1/2 is open-graph subcritical, where h∞=0.

## 2. Exact gate graph and standard percolation localization

Gate vertices can be indexed by layer s and physical pair's left endpoint x on infinite line, x parity determined by s. Edges between gates at adjacent layers sharing physical site have displacement (Δs,Δx)=(±1,±1), no parallel edges. The integer rotation (u,v)=((s+x)/2,(s−x)/2), after harmless parity origin offset, identifies the full bi-infinite gate graph with the nearest-neighbor square lattice Z²; open interlayer wire Bernoulli q exactly corresponds to independent bond occupation. A finite T-depth gate strip deletes all outside vertices/edges and adds independent terminal leaf edges; EPR bottom legs do not connect gate vertices. Thus the internal component from a specified gate root is stochastically a subset of its root cluster in full Z² bond percolation, by coupling all deleted bonds. Projective monitoring p is exactly closed-bond probability, not an effective quantum threshold.

Use classical square-lattice bond p_c=1/2 (Kesten) and subcritical sharpness, e.g. Duminil-Copin–Tassion “A new proof of the sharpness of the phase transition for Bernoulli percolation on Z^d”, arXiv:1502.03051, Theorem1.1(1), which gives for each fixed q<1/2 exponential probability that a full cluster reaches graph distance R. We only need **one-arm radius**, not exponential volume (which is also known but unnecessary here). In gate coordinates reaching spatial displacement R or temporal displacement R implies graph distance≥R (each step changes each coordinate by one). Therefore

 Pr_q(root component extends spatially farther than M) ≤ C_q exp(−κ_q M),    (1)

uniformly in strip depth T, with terminal root leaf imposing at most an extra shift of one site. Likewise probability active top gate reaches bottom layer1 is ≤C_q exp(−κ_q(T−1)). Constants depend on fixed q and may deteriorate approaching q=1/2; no uniform near-critical assertion.

For finite even ring and M<L/4−O(1), the stopped exploration deciding whether the rooted component leaves spatial radius M is measurable entirely in mask columns within radius M+O(1) for all time layers. This neighborhood lifts injectively to infinite-line strip (same matching parity), and the event of any open exit is decided by that exploration, without following paths outside. Thus (1) also holds for the finite-ring local escape event, regardless T or potential winding elsewhere. If component remains local, its exact source-gauged causal Haar/Born ensemble law equals infinite line's, since shape/labels determined there. No independence of original posterior from far record presumed; use audited component factorization after measured-source gauge, which is exact statistical reparametrization for each fixed mask and outcome.

## 3. Truncation and uniform finite-L concentration in this regime

As in the previously audited logarithmic operational theorem, root reward Z_i=S_a(C_i)/o_i for active open top root, zero otherwise, is in [0,b=ln d]. Sum over roots has distribution of total actual entropy because tensor product component additivity and factorized reparametrized conditional ensemble. Instead of truncating total edge count, put X_i=Z_i when component entirely contained in spatial radius M of root, otherwise zero. Its zero/shape decision is local masks in radius M+O(1), including all T rows. By (1),

 E(Z_i−X_i)≤b C_q e^(−κ_q M).

Finite ring and infinite line agree exactly on this truncated expectation by local lift. Therefore for μ_{L,a}=E Σ X_i,

 |Eπ S_a−L h_{T,a}|≤2 b C_q L e^(−κ_q M),
 |μ_{L,a}−L h_{T,a}|≤ b C_q L e^(−κ_q M).   (2)

Taking L→∞ and then M→∞ proves existence of h_{T,a}, all fixed finite T and all orders, without Hartley continuity. At distant roots (>2M+O(1) cyclic distance) local mask neighborhoods disjoint; conditional on full mask, every nonzero truncated reward there belongs to a distinct component, with independent gauged Born ensemble, each law solely local shape. Thus joint independence within any such separated set after integrating independent mask data; not just pairwise. This is exactly the previous operational proof; the modification of stopping by spatial radius does not alter it.

Color distance dependency graph in R≤4M+O(1) classes. Covariance and Hölder lower-tail estimates from previous proof apply to X_i∈[0,b]:

 Var(Σ X_i)≤R b μ_{L,a},
 Pr(S_a≤μ_{L,a}/2)≤exp[−(1/2−e^−1) μ_{L,a}/(R b)].   (3)

For clarity second estimate is Markov on e^(-θΣX), θ=1/(Rb), Hölder over colors, independence within color, and convex chord e^(−X/b)≤1−(1−e^−1)X/b. We bound lower tail of actual entropy by X sum lower tail; no need probability of no large component globally.

## 4. Exact entropy-order comparison at temporal exponent scale, all q<1/2

Upper h_T≤b C_q e^(−κ_q(T−1)) by active top root probability from Section2 (all entropy per-root bounded b). Lower use isolated directed path events as proved in previous all-d potential theorem: for prescribed terminal root 2^(T−1) disjoint path options, probability at least q^T p^(2T) each, first surviving output π_d, subsequent rank-two g_1 pair multiplier λ=d/(d+1), entropy dominates projected pair. Therefore h_T≥c_d [2λ q p²]^T>0 for all fixed positive q,p; this lower did not require small q. The base <1 (trivially q<1/2, λ≤1,p≤1). Thus announced exponential lower/upper and positive <1 roots.

For a≥1, let h_min=h_{T,∞}. Rényi monotone gives h_min≤h_{T,a}≤h_T. Need temporal lower of h_min with no assumption of single-wire bottlenecks in potentially broad components. Use infinite-line root law, and restrict to components contained in spatial radius M=ceil(A T) of the root. By (1), omitted entropy expectation≤C e^(−κ A T); choose fixed A so this is o(h_T) using the isolated-path exponential lower. In each retained component, number o of top leaves is ≤2M+O(1)=O(T), even if component contains many gate vertices in time. Write normalized conditional physical posterior's largest eigenvalue as 1−ε, and Z_min=S_∞/o. Its total physical dimension ≤d^o, so

 S_1 ≤ h_binary(ε)+ε ln(d^o−1) ≤ h_binary(ε)+ε o ln d.

For every fixed δ∈(0,1), h_binary(ε)≤C_δ ε^(1−δ) on [0,1] and S_∞≥ε. Divide by o to get

 S_1/o ≤ C_δ (ε/o)^(1−δ) o^(−δ) + ε ln d
       ≤ (C_δ+o ln d)(ε/o)^(1−δ)
       ≤ C_{d,δ,A}(T+1) Z_min^(1−δ).

Here ε/o∈[0,1]; last inequality ε/o≤Z_min, and no rank≤d assumption. Set truncated rewards to zero outside retained active components; above inequality then holds pointwise on the whole normalized root/mask/Born probability space. Jensen for x^(1−δ) concave gives

 (1−o(1)) h_T ≤ C_{d,δ,A}(T+1) (h_min)^(1−δ).

Taking logs and using h_T≥c u^T and h_min≤h_T shows

 0≤ln h_T−ln h_min ≤ [δ/(1−δ)] |ln h_T|+O_{δ}(ln T),
 limsup (ln h_T−ln h_min)/T ≤ [δ/(1−δ)] |ln u|.

Let δ↓0 after T→∞: log difference=o(T), and same for all a≥1 by squeeze. Thus both liminf/sup temporal roots equal r_−/r_+. This proof is independent of the small-q renewal and uses spatial radius, no unjustified rank cap on large broad components.

## 5. Operational criterion at T_L=O(ln L)

Choose M=ceil(A' ln L) with A' sufficiently large depending on fixed q and the time bound C_0, so error in (2) is negligible relative to L times either h_T or h_min. This is possible from exponential lower h_T≥c u^T and the just-proved log h_min=log h_T+o(T), both at worst L^{-O(1)} in the window. Hence Eπ S_1=(1+o(1))H_L, μ_min=(1+o(1))L h_min=H_L L^{o(1)}, and Eπ S_∞ same. If H_L≥L^ε eventually, μ_min≥L^{ε-o(1)}≫ln L. From (3),

 Eπ λ_max(posterior) ≤ e^(−μ_min/2)+exp[−C μ_min/ln L] ≤2 exp[−C' μ_min/ln L].

All actual encoded-law details follow the previously audited exact logarithmic operational proof Sections4–5, now supplied with this exponential bound at any fixed subcritical q:
- For random Haar isometric input V:K→D, independent of future controls, expected integrated encoded reference-record trace error against π_K times maximally mixed record is ≤√(2K Eπ Trσ_y²)≤√(2K Eπ λ_max). This uses exact effect normalization and conditional code Born weights, not replacing them by π probabilities. Pick one deterministic frame with at most expected error; Uhlmann averaged actual encoded outcome recovery gives entanglement infidelity ≤2η and dimension-correct diamond error ≤2K√(2η). Choose lnK equal small constant multiple of μ_min/ln L (round integer), then diamond error→0 and lnK≥H_L L^{−o(1)}. K≤d^L holds since μ_min≤L ln d and divisor ln L.
- For arbitrary CPTP initial encoder and record-conditioned decoder with no outside quantum bypass, expected physical conditional entropy (under actual encoded law) is ≤Eπ S_1 by concavity of entropy perspective and exact right product-Weyl twirl absorbed into full first matching Haar gates. Coherent information of recovered logical channel ≤this mean by conditional entropy/data processing; fidelity→1 implies (1−o(1))lnK≤mean+o(1) by dimension-K conditional entropy continuity. If H_L→0, each encoded conditional physical state has near-pure marginal on average; normalized projection onto its top eigenvector creates product RQ comparator with trace distance≤√S(Q_y). Same decoder and actual probabilities preserve product separability up to mean distance≤√Eπ S_1, so entanglement fidelity≤1/K+√Eπ S_1. This is uniform in all K and encoders, and does not require growing-D entropy continuity.
These are the exact audited operational lemmas, with the earlier crude component tail replaced by (1). Substitute Eπ S_1=(1+o(1)) H_L to obtain stated criterion. At T=c ln L, temporal liminf/sup roots bound H_L between L^{1+c ln r_−−o1} and L^{1+c ln r_++o1}; the same log-scale comparison of min entropy holds. This yields the bracket statement (strict below lower-root threshold, strict above upper-root threshold). If H_L near constant or subpolynomial and not tending zero, nothing is asserted about reliable dimensions except the general entropy/coherent-info upper. No inference from iterated limits alone.

## 6. Exact Hartley temporal root

Define b_n as in Section1 on gate rows 0,…,n of infinite strip; root a chosen gate on top row n, connection to any gate on bottom row0. By even translations/reflection and matching time/parity shift, b_n independent of root spatial coordinate and starting matching parity. (Each root gate at given row is already equivalent by translations of 2 sites.) b_0=1. For any s,t≥1, consider the upper substrip rows s,…,s+t; on event upper root connects to some gate in row s, select one such bottom endpoint measurably (e.g. nearest spatial displacement with deterministic tie). The lower strip rows0,…,s has independent bonds, since no same-row edges and the two strips' interlayer wire sets disjoint despite shared row s vertices. Conditional on chosen endpoint and upper event, probability of connection in lower strip from that endpoint to row0 equals b_s by symmetry. Concatenating two open paths gives connection across whole strip. Therefore b_{s+t}≥b_s b_t. b_n≥q^n via a fixed directed path, and b_n≤C e^-κ n by one-arm. Fekete for log-superadditive sequence yields r_H=lim b_n^(1/n)=sup b_n^(1/n)∈(0,1). This argument concerns confined crossing, without invoking unconstrained point-to-point inverse correlation length or Ornstein–Zernike asymptotics.

For top site root in T-layer physical strip, active event probability = q b_{T−1}, terminal leaf independent of internal graph. Every active finite component's Kraus map from all bottom physical inputs (maximally mixed input) to all retained top outputs has rank≥d almost surely. Proof is the same polynomial witness as the audited Hartley interior slab theorem, generalized to multiple boundary legs: choose simple undirected open path from one bottom gate to the specified top root, attach one of that bottom gate's EPR input legs as free input and the top root as free output. Fix all other external bottom input indices and other top output indices to computational 0 to select a d×d minor of the full component matrix. For each path tensor identify the two chosen indices by delta, other open/reset indices fixed0 and measured output indices specified values (source gauge). Every nonpath tensor fixes all its ports respectively to those values. Contraction minor becomes I_d. This is a nonzero holomorphic polynomial in the gate entries for each fixed outcome label; product U(d²) Zariski dense by exponential local complexification, and nontrivial real analytic zeros have Haar measure zero as in previous proof. Thus rank≥d under actual Born weights, irrespective of directed path or other graph cycles. No claim of saturation of arbitrary min-cut, merely rank≥d. Therefore for active component Hartley entropy≥ln d. Restrict its spatial radius≤A T (choose A large so discarded probability≤C e^-κ AT negligible relative q b_{T−1}≥q^T) so number top leaves o≤2AT+O(1). Using per-root assignment and upper ln d,

 [ln d/(2AT+O(1))] [q b_{T−1}−C e^-κ AT] ≤ h_{T,0} ≤ ln d·q b_{T−1}.

The polynomial factor and negligible tail vanish on temporal roots, proving lim h_{T,0}^(1/T)=r_H exactly.

## 7. Exact single-wire quantum bridge exponent

This is a useful distinct lower rate even where full h_T root existence remains open. Consider every connected finite open slab shape on n≥1 gate layers, with exactly ONE specified open entering boundary halfedge to a first-row gate, and exactly one open outgoing halfedge fixed spatially (root) at last row. No other boundary wires open; all missing input ports reset pure in source gauge, outputs measured. Unlike prior irreducible renewal, endpoints need not be clean singleton rows, and arbitrary internal barriers or nonmonotone paths and cycles allowed. Every shape touches all time layers by connectedness. Its normalized causal instrument maps one d-level input to one d-level output, with complete Haar/measurement record. Right invariance of Kraus measure across unique incoming wire (deterministically absorb arbitrary U(d) into fresh receiving Haar), as earlier renewal Section3, gives scalar α_C∈[0,1] exact multiplier of rank-two g_1 (all fixed projected reference pairs), independent of rank-two input subspace.

Mask weight q^{m(C)}p^{f(C)} counts every open internal wire and *outgoing* root, excludes unique incoming halfedge, and measured incident closed wires once (including all missing boundary ports; if two endpoints inside, counted once). Set

 B_n(d,q)=Σ_{all such rooted slab shapes C} q^{m(C)}p^{f(C)} α_C.

This sum is finite as real nonnegative expectation: if the incoming cut is assigned independent Bernoulli bonds too, requiring its unique incoming halfedge open gives exactly q times this weight. Distinct rooted connected shapes including entering position give disjoint mask events. For open outgoing root and connected to bottom entering wire, the internal gate component spans n layers, so q B_n≤q b_{n−1}, i.e. B_n≤b_{n−1}. Here entering/outgoing halfedges are dangling external leaves, so their open/closed assignments do not connect other gate vertices; all other boundary ports on component required measured. Infinite line a.s. finite components by subcritical coupling. Thus B_n≤b_{n−1}≤C exp(−κ(n−1)). Positivity and lower B_n≥[2λ q p²]^n by summing 2^n rooted directed paths with clean gates and α=λ^n, unique input halfedge part of path, closed incidence at most2n and all disjoint after requiring entering wire; no topology beyond no parallel needed.

For fixed lengths n,m, concatenate any two such slabs at their uniquely matched open boundary: beginning from fixed top outgoing root of upper slab, its entering wire position fixes the outgoing root of previous lower slab. Translation/reflection/parity symmetry makes shape sums independent of position. Both slabs occupy disjoint gate time rows. At concatenation interface there is exactly one open connecting wire; all other wires incident to either endpoint row vertices are measured, even if some have both endpoints within the full combined component. The underlying connected component has unique decomposition at this *specified temporal cut* (restrictions connected and each obtains new boundary halfedge). No need assume this is a triple-width clean barrier. Open weight exponents add exactly (incoming omitted, preceding outgoing included), and closed incidence count of combined slab is at most sum of the two counts (shared measured wires were counted twice and now once). Since 0<p<1, combined mask weight is **at least** product of two weights. This addresses the local shared-closed-edge issue that prevents exact renewal equality at arbitrary singleton cut. The source gauge still makes measured wires independent pure reset at sink and source-specific outcome labels; if a measured wire connects the two slabs, only source instrument has its outcome label and downstream receiving Haar is right-rotated for each fixed label. Thus combined efficient instrument is composition under product base Haar×counting labels, with actual Born cascade. The rank-two potential multiplies exactly α_combined=α_lower α_upper by conditional scalar identity and homogeneity. Distinct pairs of shapes at fixed cut give distinct combined shapes because cut restrictions and open boundary connection recover them, so summing all products proves B_{n+m}≥B_n B_m. Fekete yields exact r_B=lim B_n^(1/n)=sup B_n^(1/n)>0 and ≤r_H by upper.

To compare to actual h_T, append a fixed one-gate prefix from two bottom EPR inputs, with one output retained at incoming wire of chosen n-slab (first physical gate maximally mixed π_{d²}, surviving π_d), and a fixed one-gate clean suffix terminating a specified final root, with chosen incoming port from slab's outgoing wire. Prefix mask q p, suffix q p² (incoming omitted); exact combined mask probability ≥their product times slab mask weight because shared closed incidence only improves. Actual conditional g of chosen rank-two reference pair begins 1/d after prefix, multiplied by α_C through slab and λ through suffix. Final entropy≥c_d g (rank≤d after first prefix), unique top leaf. Distinct slab shapes yield disjoint whole-component occurrences by cut restrictions, so

 h_{n+2} ≥ c_d' q² p³ λ B_n.

Absorb constants and take temporal roots to get r_−≥r_B. Supremum Hartley upper h_T≤h_T,0 gives r_+≤r_H. Together with positive isolated path bound completes Section1. In the very-high-p proven renewal region, entropy root can be obtained by clean irreducible slab renewal; no assertion of equality with our more general B_n beyond that proof. A possible future route would control broad endpoint/irreducible components relative to bridge transfer weights. This note does not establish such a comparison.

## 8. Priority and limitations

Classical Kesten square-lattice critical probability, Duminil-Copin–Tassion arXiv:1502.03051 subcritical exponential one-arm, Fekete superadditivity and standard random-code/entropy tools are explicitly credited. No new classical percolation theorem claimed. The quantum statements are (i) exact comparison of entropy-order exponents ≥1 and operational memory-size criterion in entire open-bond subcritical regime using actual quantum component ensembles; (ii) exact scalar Hartley and single-wire bridge temporal roots, giving rigorous lower/upper exponents for arbitrary finite local d. Previous high-monitoring native renewal supplies exact quantum r only near q=0; this extension does not resolve the general quantum temporal exponent or the low-monitoring positive-phase problem. Historical priority requires external review; no statement of community recognition or textbook impact.

## AI disclosure

AI assistance was used to develop the mathematical arguments, check their details, and prepare this written proof. The recorded verification is independent internal mathematical auditing, not full Lean formalization or external peer review.
