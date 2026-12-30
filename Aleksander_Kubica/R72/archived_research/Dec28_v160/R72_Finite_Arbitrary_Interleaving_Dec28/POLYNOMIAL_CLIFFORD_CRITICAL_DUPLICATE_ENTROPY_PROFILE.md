# Exact polynomial Clifford critical window after local duplicate-label entropy correction

December 28, 2026. Candidate resolving a genuine polynomial critical resonance in a native 1D model. Local Choi supplied entropy is correct at leading order but NOT at fluctuation scale: adjacent fault slots can carry exactly the same propagated Pauli label, causing an extensive-in-fault-count entropy deficit O(n/ln n), larger than the nominal Gaussian width √(n ln n). We identify the precise deterministic correction constant using local Pauli return multiplicities, then prove a corrected complete-reference Gaussian critical profile. Also combines with macroscopic rare Poisson stage at resonance. Scope deliberately 1D uniform Clifford with stochastic fixed Pauli X faults and polynomial exponent β>3 (global-time isolation high probability). No arbitrary non-Clifford or β≤3 claim.

## 1. Model and statement

Even n qubits on periodic 1D ring, alternating full-matching brickwork, independent uniform two-qubit Clifford gates. Each ordinary layer each site has stochastic X conjugation with probability p=n^-β, fixed β>3, otherwise identity. Let a=ln1/p∼β ln n, t ordinary depth, M=n t slots, μ=M p, w=sqrt(n a). All logarithms natural. Fix c0∈(0,ln4] and z∈R; ordinary depth chosen below using deterministic correction κ.

Let κ_return be the average (over finite spatial/time brickwork phases) E ln L_∞ of the two-sided infinite-line propagated local X return multiplicity: starting local X at event row/site, count all times (forward and backward independently generated ideal Clifford layers by corresponding periodic schedule) at which the evolving Pauli equals any single-site X, including starting occurrence. These are counts of same global propagated label appearances; see section2. Then 0<κ_return<∞, in fact ≥ln2/15. Define t by

    n t [h(p)−p κ_return] = c0 n + z sqrt(n a) + o(sqrt(n a)),

e.g. floor of positive quotient (rounding cost n h(p)=o(1)). h binary entropy. Thus t p a→c0, μ a∼c0 n.

Optionally append one independent macrorare stage at one fixed site, every row stochastic X probability p_B=e^-αn, T=floor(λ/p_B), α,λ>0 fixed. Other sites noiseless, same Clifford brickwork. Rare count K_B→Pois(λ). If absent take K=0 deterministic. Let C=c0+α K (or c0 absent rare).

Then all min/restart/τ complete half diamond distances of actual full channel tend in probability to

    Pr[C<ln4] + Pr[C=ln4] Φ_G(−z/√c0),

Φ_G standard normal CDF. In particular ordinary-only c0=ln4 has corrected Gaussian window, including exact resonance. If instead ordinary depth tuned by SUPPLIED entropy n t h(p)=c0 n+z sqrt(n a)+o(w) with no κ correction, then same nonresonant branches, but each resonant branch has loss→1, because κ μ≫w. Thus nominal supplied entropy window at polynomial rate is shifted at second order by κ μ=Θ(n/lnn), not the uncorrected mesoscopic Gaussian scale. This is an exact dynamical critical-profile theorem under stated scope, not a claim arbitrary polynomial codes.

## 2. Duplicate classes and local return constant

Given fixed ideal ordinary gates, let U_j total ideal prefix through row j, W_(v,j)=label(U_j† X_v U_j) ∈G=(Z_2)^(2n){0}. Actual Pauli faults multiply in common input frame; phases irrelevant, net label sum. At one row, n labels W_(v,j) distinct by invertible Clifford action. Equality W_(v,j)=W_(u,k) for j<k iff intervening ideal gates propagate X_v to X_u in corresponding forward frame, depends ONLY gate layers between j and k, not earlier prefix. Reverse equality similarly.

Prior constant block heatbath spectral gap on nonzero Pauli labels: for fresh g-layer stretch, transition probabilities each ≤1/(q−1)+κ_gap^floor(g/b), q=4^n, κ_gap<1 fixed. This follows from local Clifford uniform pair nonzero Pauli transition and root-audited graph-gap proof; using inverses/reverse schedule also same (uniform Clifford inverse law). For any two slots separated by >L0=A ln n, equality probability≤1/(q−1)+κ_gap^floor(L0/b). Total M=n t polynomial in n (fixed β, t∼c0/(p a)); union over ≤M² pairs. Choose fixed A large enough that failure probability ≤n^-10 (or any fixed power) for large n. Let G_loc event: all duplicate equivalence classes have temporal span≤L0. On G_loc, class size L_w≤L0+1 because at most one occurrence per row.

Define local multiplicity ℓ_(v,j) even on bad gates as count of equal labels among all slots at rows within ±L0 of j (clipped physical boundaries), includes own, ≤2L0+1. Every equality computable from intervening ideal gates, so ℓ depends only gate rows [j−L0+1,j+L0], not global prefix. On G_loc, ℓ equals its true class size.

For infinite-line local return process, probability at time distance g of evolving X being any local X is bounded by

    C sqrt(g+1) κ_gap^floor(g/b)

uniform phases, exponential tail. Reason: lightcone on 1D at g contains ≤2g+1 sites, so finite-ring return probability to any local X in that cone ≤sqrt(2g+1)·ℓ2 distance to global nonzero uniform + (2g+1)/(q−1) via Cauchy–Schwarz. For fixed g then n→∞, finite-ring local process agrees exactly infinite line, stationary term vanishes. Same backward. Thus expected number of returns summed over times finite, L∞ finite a.s. and E L∞≤constant. Jensen gives E ln L∞ finite. At next row, active pair's uniform Clifford maps specified local X to same local X with probability1/15 (uniform nonzero two-qubit Pauli labels), so E ln L∞≥ln2/15. Average phase constants κ_return (finite parity/time phases) stable. This provides deterministic positive κ, no need evaluate numerically.

For finite n, interior rows distance>L0 from start/end have local distribution exactly infinite truncated ±L0 (lightcone smaller than ring size), phase average. Expected difference ln L∞−ln L_trunc≤L∞−L_trunc, expected tail exponential in L0. Taking A large makes n^-10. Boundary fraction O(L0/t) times ln(2L0+1), phase imbalance O(1/t), negligible. Thus deterministic expectation of empirical

    ̄κ_n=(1/M)Σ_slots ln ℓ_(v,j)

equals κ_return+o(w/μ). Also its variance≤C L0 [ln(2L0+1)]²/t: average over rows, row averages bounded ln(2L0+1), independent if row separation>2L0 (disjoint gate windows). Hence μ(̄κ_n−Ēκ_n)=o_p(w), since variance /w²≤C n p L0 (lnlnn)²/a²→0. Consequently on high-prob G_loc,

    p Σ_classes L_w ln L_w = μ κ_return + o_p(w).

This concentration needs no assumption spatial independence within row. Finite time/space phase correction negligible at chosen depth.

## 3. Exact parity compression of physical scalar history and CLT

Given gates, original Bernoulli p faults independent per slot. Each distinct label w's parity bit is independent across label classes, with probability

    q_w=[1−(1−2p)^L_w]/2 = L_w p+O(L_w² p²)

for odd parity. Actual net propagated label is sum of these distinct-label odd bits. This is exact classical compression of history without changing actual channel. Denote parity set S and its probability v_g(S), self-information I_g(S)=−ln v_g(S), depending gates through class sizes. No approximate independence of different label classes needed: disjoint independent physical bits.

On G_loc Lmax=O(lnn), Σ L_w=M, Σ L_w²≤M Lmax. Expand binary entropy:

    h(q_w)=L_w h(p)−L_w p ln L_w+O(L_w² p² a).

Justification q_w=Lp+O(L²p²), derivative h' nearby O(a), h(Lp)=Lp(a−lnL)+Lp+O(L²p²). Sum error O(M p² a Lmax)=O(n p Lmax)→0. Thus conditional mean of I_g

    H_g=Σ h(q_w)=M h(p)−μ κ_return+o_p(w).

Conditional variance V_g=Σ q_w(1−q_w)[ln((1−q_w)/q_w)]²=(1+o(1)) μ a²∼c0 n a=c0 w², uniform G_loc, since log multiplicities≤O(lnlnn)=o(a), total q_w=μ+O(M p²Lmax)=μ+o(1), qmax=o(1). Independent centered summands have total third absolute moments O(μ a³), so Berry–Esseen ratio O(μ^-1/2)→0 uniformly G_loc. Hence conditional distribution

    (I_g−c0 n)/w ⇒ N(z,c0)

in probability over gates (CDF convergence at every fixed point), with depth corrected as above. Rounding negligible, μ a∼c0n. If nominal supplied entropy instead M h(p)=c0 n+z w+o(w), conditional mean below c0n by κ μ≫w (because μ~n/a, μ/w=√n/a^1.5→∞), so at that nominal center low-info branch probability→1.

## 4. Local-information light selection without conditioning global good event

To prove upper at sharp compressed info threshold, need handle correlation of duplicate classes with propagated labels. Use local multiplicities ℓ and condition only their small gate windows, preserving fresh long mixing gap for collision.

Choose G=C_g n large enough for exact Clifford fresh interval entrywise deviation ε_n≤e^(-3n ln4), and L_sep=G+2 L0+2. Physical ordinary history isolated if no event in first L_sep rows, any two SAME-history events separated in time strictly >2 L_sep, and count k≤C μ fixed C>1. Scalar probability1−o: initial fault expected O(n L_sep p)=O(n²p)→0; close-pair expected O(M n L_sep p²)=O(n³p/a)→0 for β>3 (more generally this explicit condition); count tail Chernoff. This regularity independent gates. On G_loc, isolated E has at most one fault per duplicate class, so its parity set S(E) contains each occupied propagated label once.

For isolated history E with k≤Cμ define purely LOCAL gate-dependent information

    I_tilde(E,g)=a k+μ−Σ_(v,j∈E) ln ℓ_(v,j).

On G_loc, actual compressed parity probability obeys I_g(S(E))=I_tilde(E,g)+o(1) uniformly isolated E. Indeed −ln q_w=a−ln L_w+O(p L_w), total nojump log Σ−ln(1−q_w)=μ+O(M p² Lmax), subtract occupied nojump contributions O(k p Lmax); both errors O(μ p Lmax)=o(1). Thus no global class count normalizer needed; μ deterministic.

For threshold h_n (may be lnq or lnq−k_B α n) and margin m_n→∞ with m_n≫ln n, m_n=o(w), retain original scalar histories E isolated and I_tilde≥h_n+m_n. Define local retained mass s_loc(g) (without G_loc). Define actual light subnormalized label distribution ν_L(g) as this retained mixture if G_loc, else ZERO. Its mass s_g=1_Gloc s_loc. On G_loc difference between s_g and compressed parity tail Pr[I_g≥h_n+m_n|gates] at most scalar isolation failure plus vanishing threshold boundary (local approximation o(1), conditional CLT). At target h resonant within w window, both tails converge as CLT; nonresonant h different by Θn similarly 0/1. Gate-bad probability→0. This avoids conditioning nonlocal class-localization event in collision law.

## 5. Light collision with local multiplicity neighborhoods conditioned

For any two fixed isolated scalar histories E,F, form ordered union of occupied physical slots, including common slots as one event; split into time clusters at gaps >L_sep. Every cluster has ≤2 events except common consideration actually stricter: any triple span≤2L_sep forces two events from same history, contradiction. A common slot belongs both histories and must be singleton because any other event at nearby time shares at least one history; its relative label cancels identically. Every two-event noncommon cluster is one E-only and one F-only. Including common canceled events in the union clusters is important: their multiplicity windows may otherwise intrude into fresh gap.

For collision of net labels E vs F, each cluster relative aggregate can be written as common ideal first-time frame conjugation of internally computed local Pauli aggregate A_C, determined only by cluster's internal gates (after first event through last). Common singleton contributes identity; relative Pauli group exponent2. Condition on ALL local multiplicity gate windows ±L0 around every occupied E/F event, and all cluster internal gate intervals. This makes light indicators I_tilde(E),I_tilde(F) fixed (they use only these local windows), and fixes identity/nonidentity status of all cluster aggregates.

If at least one aggregate nonzero, choose latest such cluster. Later clusters zero, regardless earlier frames. Gap from previous UNION cluster last event to selected cluster first >L_sep; if none, first event >L_sep by isolation. Condition further on earlier gates up through previous cluster end+L0; current local window before selected event covers at most L0 from opposite endpoint. No other occupied event windows/internal clusters intersect CENTRAL gap, so ≥G fresh independent ideal gate rows remain. Fixed gates at either end merely conjugate nonzero aggregate by deterministic Clifford permutations. Thus conditional probability that selected aggregate cancels sum of all earlier (already fixed) relative labels ≤1/(q−1)+ε_n from fresh heatbath mixing. Later zero aggregates unaffected. The event of latest nonzero choice fixed before revealing central gap. So for all fixed E,F weight of light indicators times collision on nonzero-aggregate cases ≤(1/(q−1)+ε_n)·expected local light indicator product. We can drop G_loc condition here (not independent fresh gap) to upper bound.

If ALL relative aggregates zero, every noncommon cluster must have exactly2 events with equal actual propagated label; pair one E-only and one F-only, common canceled. Thus E,F compressed parity sets identical. On G_loc retained light histories have compressed info≥h+m−o(1), so their common parity mass v_g(S)≤e^-h-m+o. Summed weighted collision of all such pairs is bounded pointwise good gates by

    Σ_(light parity S) v_g(S)^2 ≤ e^-h-m+o,

because physical retained weights assigned same parity ≤actual full parity probability, and total parity mass1. This removes the crude local neighbor-count entropy loss: exact duplicates are compressed in supplied source, not treated as rare arbitrary collision factor.

Combining for subnormalized ν_L:

    E ||ν_L||_2² ≤ [1/(q−1)+ε_n] E s_loc² + e^-h_n-m_n+o(1).      (A)

Crucially when subtracting s_g²/q, the difference E s_loc²−E s_g²≤Pr[G_loc^c]=o(1), not q times bad gate probability: baseline has explicit 1/q. ν_L mass zero on bad gates. This preserves sharp threshold even if gate-localization union bound only polynomial failure.

## 6. Ordinary-only exact critical window

Take h_n=lnq, optional rare absent. By (A),

    q E||ν_L−s_g u_G||_2²
       ≤ q/(q−1)−1+q ε_n+Pr[G_loc^c]+e^-m_n+o(1)→0.

More precisely exp(o(1)) multiplies last term. Cauchy–Schwarz/Jensen gives E||ν_L−s_g u||1→0. For fixed Clifford circuit, Pauli label TV equals complete half diamond, including subnormalized mixtures, by Bell orthogonality and triangle over unitary Pauli channels. Remaining physical history mass 1−s_g contributes ≤that mass in half diamond to uniform. Thus δτ≤1−s_g+o_p. Conditional compressed CLT section3 gives s_g→Pr[N(z,c0)>0] for c0=ln4, so upper Φ_G(−z/√c0).

Lower: for given gates, heavy compressed parity sets I_g≤lnq−m number≤q e^-m, their actual label-support Bell span rank≤number; actual Choi mass on span ≥conditional heavy scalar probability. Output marginal τ unital. For arbitrary comparator σ, trim eigenspace Q of σ eigenvalues>e^(m/2)/D (rank≤D e^-m/2), actual Choi mass Q⊗I≤e^-m/2; effect P'=(I−Q⊗I)P(I−Q⊗I) retains heavy mass−2e^-m/4 and comparator mass≤e^-m/2. Uniform min lower→CLT heavy probability Φ_G(−z/√c0), m=o(w). δ_restart=δτ, all match. At nominal uncorrected supplied entropy center, heavy probability→1 by κ μ shift, yielding loss1 at resonance.

## 7. Append macrorare Poisson: exact resonance profile

Rare stage as theorem, independent gates. Conditional count k fixed, its input-frame Pauli distribution μ_k. Prior rare cluster lemma (R72_TWO_SCALE_INFORMATION_SPECTRUM_POISSON_DEC28.md section3 or hybrid growing-count note) gives for independent arbitrary incoming SUBNORMALIZED ordinary label distribution ν of mass s:

    E||ν*μ_k||²
       ≤ [1/(q−1)+ε_B] E s² + b_k E||ν||²,
    b_k≤C_k (1+L)^k T^-k=exp(−kαn+O_k(lnn)), k≥1.

Reason good rare pair latest nonzero fresh gap one-point collision, weight s²; bad rare time patterns overlap/cluster count, target ordinary difference probability≤purity by Cauchy. No normalized mass assumption; k=0 identity. Rotate ordinary to output error frame by its ideal unitary, preserves norm and mass, independent rare gates.

For fixed k set ordinary compressed threshold h_n=lnq−k αn. Light ν_L from sections4–5. Plug (A) into rare collision:
q times residual b_k e^-h-m ≤exp(O_k ln n−m)→0 since m≫lnn. q times b_k times ordinary baseline O(1/q)→0; rare uniform baseline after subtract s_g²/q vanishes. Thus ν_L*μ_k mixes to s_g u in expected TV. Remaining actual ordinary history mass complement gives upper conditional δτ≤1−s_g+o_p (uniform bounded expectation). For k=0 h=lnq as section6. Conditional CLT gives 1−s_g→1 below macroscopic threshold c0+kα<ln4, 0 above, Φ_G(−z/√c0) at equality.

Lower for any finite set of counts k≤Kmax: heavy ordinary compressed parity sets I_g≤h−m have number≤exp(h−m), rare k-slot support≤binom(T,k)≤exp(kαn+O_k(1)). Composition label support rank≤q exp(-m+O_k(1)); union finite counts still q e^-m+O(1), no issue h negative (heavy empty). Actual Choi mass on union≥Σ_{k≤Kmax}Pr[K_B=k]·conditional ordinary heavy probability; independent scalar count. Uniform arbitrary comparator trim as before. Upper convex mixture of conditional count channels, truncate tails; both ordinary light error expectations o and random mass CLT convergence bounded. K_B⇒Poisson λ in total variation. Let Kmax→∞. All three distances converge to stated Poisson/Gaussian hybrid including equality. With nominal uncorrected ordinary supplied entropy, equality branch instead loss→1, giving Pr[c0+αK≤ln4]. Multiple fixed rare stages can iterate earlier conditional convolution lemma similarly, but one is stated for clarity.

## 8. Scope and significance

Exact critical ordinary entropy correction κ_return μ from local duplicate Pauli labels is larger than count Gaussian width, so leading local Choi Shannon entropy theorem cannot be naively extended to uncorrected polynomial critical window. Corrected critical profile established for 1D uniform local Clifford, deterministic X faults, β>3 global-time isolation. This is a substantive local geometric correction, explicitly defined by infinite-line finite-return multiplicity. No arbitrary non-Clifford, arbitrary noise mark, β≤3, or critical general CPTP claim. Prior uncorrected mesoscopic hybrid theorem remains valid because μ small enough that local entropy deficit O(μ) is o(w). Primary BHH heatbath gap, standard classical Berry–Esseen and Pauli exact diamond/TV credited; primary Gour/Mele/Dalzell prior scopes as before. Historical priority unconfirmed. Candidate pending root independent audit. AI-assisted research.

