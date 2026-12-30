# Logarithmic complete information forgetting in dense one-dimensional noisy random circuits: universal fixed-noise upper coefficient

2026-12-27. Consolidated written proof for independent audit. This establishes logarithmic order with a candidate new universal **fixed-noise asymptotic coefficient**, not a new priority claim to logarithmic full-diamond forgetting itself, the exact optimal cutoff constant, or a uniform vanishing-noise result. IMPORTANT PRIMARY PRIOR: Antonio Anna Mele (contributor), *Only the last O(log n) layers matter: Polynomial-time classical simulation of random quantum circuit sampling with non-unital noise in 1D and beyond*, Hexagon 2612.03973v2, December 22, 2026, https://hexagonmath.org/pdf/2612.03973v2, Theorem 1 already proves arbitrary-connectivity full-diamond logarithmic forgetting with noise-dependent rate and all-input/restart supremum. Its Theorem G.1 already proves a logarithmic lower via disjoint cones and fixed product inputs. Our narrower 1D theorem improves the asymptotic coefficient's noise dependence and lower comparator guarantee; see Section11. The cone profile and margin method is explicitly credited to Go–Jeong–Oh–Lim (arXiv:2612.34989v1, Appendix F); the tagged support refinement, Kadison–Schwarz local-prefix upgrade, and reference-bit lower test are separate deductions. No historical-priority assertion.

## 1. Statements and order of limits

Let n be even. On an n-qubit periodic nearest-neighbor chain, alternate its two perfect matchings. At every scheduled edge apply an independent full Haar U(4) gate, or more generally draw independently from any exact unitary 2-design on U(4) (gate ensembles can differ). Follow each matching layer by the same fixed single-qubit CPTP noise channel N on every site. Let Φ_d be the realized depth-d full-system channel, τ_n=I/2^n, and R_ω(X)=Tr(X)ω a replacer. Half diamond is channel distinguishability with arbitrary input entanglement/reference.

**Upper.** There are absolute constants C,c>0 and, for each fixed nonunitary qubit channel N, finite constants K_N,d_N,m_N such that for sufficiently large n and depths d in the fitting regime specified below,
    E[½||Φ_d−R_(Φ_d(τ_n))||diamond] ≤ K_N n exp(−c d).
In particular for every fixed nonunitary N and fixed or inverse-polynomial error/failure targets ε,η>0, depth
    d ≥ C ln[n/(εη)] + C_N
suffices with probability≥1−η for actual-restart half diamond≤ε, eventually as n→∞ at fixed channel. Here C is absolute even as fixed channel is chosen arbitrarily weak; C_N and onset/system-size constants may diverge as N approaches unitary. This is NOT uniform if N=N_n tends to unitary as n→∞. Replacement channels forget immediately. For extra depth after forgetting, CPTP continuation preserves achieved error; we do not assert our exponential-in-d estimate past the fitting regime.

**Lower.** If N is not a replacement channel, writing affine Bloch map x↦Bx+b_vec and u=||B||F²/3>0, then on same architecture for any fixed ε0>0 and
    d≤(1−ε0) ln n/[−ln(2u/5)],
the minimum over ALL output states ω of ½||Φ_d−R_ω||diamond tends to1 in probability. Thus for each fixed nonunitary nonreplacement channel the complete forgetting depth order is Θ(log n), a qualitative order already present in the prior literature. Upper/lower coefficients are not matched optimally. The lower also holds for unitary noise (where forgetting never occurs, trivially).

We use natural logs. All expectations over independent gate draws. Full-system arbitrary-reference supremum taken for each realized circuit, prior to expectation; no circuit-independent probe limitation in the theorem.

## 2. Single-site parameters and exact pair moments

Write u=||B||F²/3, b=||b_vec||, ν=1−u. For a nonreplacement nonunitary qubit CPTP, 0<u<1: singular values B≤1 by trace-distance contraction on antipodal states; equality u=1 forces all singular values1 and b_vec=0 by Bloch ball positivity averaged on sphere. Orthogonal Bloch maps with positive determinant are unitary conjugations, negative determinant transpose composed with unitary not CP (Bell partial transpose negative). B=0 exactly a replacement.

We need qubit bias inequality
    3u≤(1−b)(3−b), hence b≤ν.                            (1)
Here is an independent short proof. Normalized Bell Choi J has input marginal I/2 and output marginal N(I/2) eigenvalues (1±b)/2. Let λ largest Choi eigenvalue with normalized eigenvector ψ, so J≥λ|ψ><ψ|. Partial traces yield λ λ_max(ψ_R)≤1/2 and λ λ_min(ψ_B)≤(1−b)/2 by PSD order. Schmidt spectra equal, add to get λ≤1−b/2. Vector (1−b/2,b/2,0,0) majorizes Choi eigenvalues (first entry≥1/2 and sum1), so convex square sum bounds Tr J²≤(1−b/2)²+(b/2)². Pauli expansion gives Tr J²=(1+b²+||B||F²)/4. Rearrangement yields (1); 3ν≥4b−b²≥3b since b≤1. Also sphere average positivity gives u+b²≤1, hence
    r=u+b²/3≤1−2ν/3<1.                                   (2)

Normalized Pauli basis on each site is I,X,Y,Z, on a pair 15 traceless labels. Under Haar conjugation the real coefficient matrix on traceless pair labels is orthogonal adjoint representation, with mean zero and second moment
    E O_(ij) O_(kl)=δ_ik δ_jl/15.
This follows by two-copy Haar twirl on traceless Hermitian operators: invariant span I,swap, overlap fixed by trace inner products; identity coordinate fixed separately. Exact unitary 2-design gives identical one/two-copy moments by definition. Therefore after independent full matching pair twirls, Pauli coefficient cross covariances vanish for distinct full strings, and diagonal squared mass of nonempty pair support is redistributed uniformly among its 15 traceless labels. Conditional on resulting support set, axes uniform independently over its occupied sites (each support pattern has 3^|S| labels equal weights). Pair support transition if active: left-only and right-only each1/5, both3/5; if empty stays empty. We call this mathematical transition the heatbath support rule. Noise directions need not align with any chosen Pauli basis.

In Schrödinger picture N(I)=I+b_vec·σ and N(σ_a)=Σ B_(ka)σ_k. After twirl axes averaged, squared mass per occupied site multiplied by u (support remains occupied; TP no identity component), each empty site can stay empty factor1 or birth occupation factor b². Positive support transition holds after each twirl even if previous noise creates cross covariance, because independent next full twirl kills cross terms. In Heisenberg picture N†(I)=I and N†(σ_a)=b_a I+Σ B_(ak)σ_k. For each occupied axis row total squared outgoing weight ≤1 since unital CP contraction implies |b_a|+||B_row||≤1. After twirl axes averaged, total outgoing per occupied site r=u+b²/3; normalized by r, identity deletion probability b²/(3r), retention u/r. Empty site cannot birth nonidentity in Heisenberg. All these are exact second-moment support recurrences, NOT physical independent Pauli trajectories.

## 3. Enlarged forward cone and reset square weight

Credit: Go, Jeong, Oh, Lim, *On the complexity of random circuit sampling under general single-qubit noise*, https://arxiv.org/pdf/2612.34989v1 Appendix F, Proposition F.1, Lemmas F.2–F.3. They establish fixed-input (independent of cone gates) average joint trace-norm forgetting of one reset even with reference. We reconstruct their profile estimate below, then strengthen its decay by tags and convert to uniform complete diamond using an additional prefix. Their measured suffix Corollary2 and sampling Theorem5(i) do not themselves imply this theorem.

Fix first-layer matching pair A and a length ℓ suffix. Its enlarged forward cone C includes A and m neighboring pairs each side in first row, then in each next row all gates touching any previous row wire. In alternating 1D chain, row k consists of k central gates reachable from A and m margin gates each side; final wire interval I has M=2ℓ+4m qubits. A wire stays inside after first entering. For n>2ℓ+4m+O(1), unwrap ring to exact open infinite-chain pattern. Cone channel F_C acts on I with dormant wires idle until entry, containing included gates and noise on their outputs. All other suffix operations form outside channel Λ_A, order preserved, identities at omitted slots. Every outside op later than an inside op uses as-yet unentered/disjoint wires, hence commutes with that op. Reorder all outside ops before inside:
    Φ_suffix=(F_C⊗id_Ic)Λ_A.
No outside operation touches A; Λ_A commutes with D_A=reset A to τ_A⊗Tr_A. Inside and outside gate draws independent.

For output Pauli P on I define
    L_P=(id−D_A)† F_C†(P),  Q_C=Σ_P L_P²≥0.
Each ||L_P||op≤2 by unital CP contractions, so
    ||Q_C||op≤4·4^M.                                      (3)
Exact Haar input Pauli conjugation can be absorbed into first gate of each wire (wire untouched before first entry). For exact 2-design, full law need not invariant but all expectations of Q_C unchanged: Q_C quadratic in each gate adjoint, bidegree (2,2) in U and conjugate; right multiplication by fixed Pauli preserves exact two-copy twirl, independent averaging gates. Since D_A commutes input Pauli conjugation, this absorption conjugates Q_C by input Pauli. Thus E_C Q_C commutes with all Pauli strings and is scalar
    E_C Q_C=Z_ℓ I.
Normalized Pauli orthogonality and adjoint trace duality give
    Z_ℓ=Σ_(Q:Q|A≠I_A) Σ_P E_C [Tr(P F_C(Q/2^M))]^2.       (4)
This is total Schrödinger squared Pauli support mass through cone starting weight 3^|S| 1_{S∩A≠∅} over supports S (all allowed input Paulis).

We will prove **absolute exponential suffix weight**:
    Z_ℓ≤K_N exp(−c_z ℓ)                                   (5)
for noise-dependent finite margin m=m_N, prefactor K_N, and absolute c_z>0 valid all fixed nonunitary nonreplacement qubit channels. No uniform margin/prefactor as ν→0. Sections 4–6 prove (5).

## 4. Credited ordinary margin/profile estimate

Put g=1+b², B0=0, B1=u/5, B2=u(2g+3u)/5 (B_j scalar here, not Bloch matrix). For subset J define F(J)=sum support weights on supports contained J. On one gate and its following noise, let j=0,1,2 number selected output sites of gate; let J0 replace those by no inputs of gate, J2 by both inputs. Exact profile update
    F'(J)=(g^j−B_j)F(J0)+B_j F(J2).                        (6)
If incoming pair empty, output noise contributes g per selected site; unselected forced no birth. If incoming active, j=1 admits only selected singleton Haar probability1/5 with noise u; j=2 admits two singleton possibilities total2/5 with ug and double3/5 with u². This gives B_j and positive difference of input subprofiles. (1) implies 2g+3u≤5−4b+3b²≤5, B2≤u<1; coefficients nonnegative. Disjoint gate updates compose independently.

Define h_j(z)=g^j+(z²−1)B_j for 1≤z≤4. h0=1 and direct algebra
    h2(z)−h1(z)²=(z²−1)(16−z²)u²/25≥0.
Hence h_j≤h2^(j/2). Margin sequence s0=4,
    s_(i+1)²=g²+(s_i²−1)B2.
First s1=g+3u≤4 by (1), monotone recurrence decreases to
    s_*²=1+(g²−1)/(1−B2),  s_*≥g.
If b=0, s*=1 and u s_*²<1. If b>0, u≤1−b gives s_*²≤1+2b+b³≤4. Also
    D=(1−B2)−(1−b)(g²−B2)=1−(1−b)g²−b B2
is decreasing in u; at u_max=(1−b)(3−b)/3 direct expansion
    15D=b²(12b³+b²+2)>0.
Thus (1−b)s_*²<1 and u s_*²<1. Choose m finite with s=s_m<5/2 and λ=u s²<1. If ν small we can additionally choose s²≤1+4ν because s_*²−1≤(2ν²+ν⁴)/ν≤3ν by (1), B2≤u. All s_i≥g≥1.

Assign factors f_i on row output wires: margin gate at distance a<m from nearest end gets s_(a+1) on both outputs, central gate distance≥m gets s. Newly entering dormant wire before first gate factor4. In alternating geometry each next gate at distance a receives prior output wires from neighboring gates of nearer-end distance ≥a−1, hence input factors ≤s_min(a,m) (edge newly entering one ≤4); central input factors≤s. In first row use initial factors1, constant below covers all input labels. For an ordinary gate with selected j outputs, previous selected input product ≤1 or z² in two branches, so (6) bounds product-factor update by h_j(z)≤h2(z)^(j/2), at most assigned output factor product (for central h2(s)≤s² by decreasing sequence). This is the margin product estimate.

Ordinary tagged-reach count proof from Go, included for strong noise. Let A_k be 2k central reachable sites after row k, A0=A. Initial profile F0(J)=4^|J|−4^|J\A|, zero if misses A, else bounded by C |J∩A| with C=4^(4m+2) for first-row wires. Each later new dormant wire contributes factor4 per selected wire, independent of initial label restriction on A. We induct
    F_k(J)≤ C u^k |J∩A_k| ∏_(i∈J) f_i.
In row update distribute prior reachable count additively over gates. Only central gate has any prior reachable input. Count zero in branch selecting no inputs; ≤2 in selecting both, with coefficient B_j and input factors≤s². Relative to assigned output factors s^j its contribution ≤2B_js²/s^j≤ju (j1 uses s<5/2, j2 uses B2≤u). Other gates ordinary factor upper. Sum gives u times selected central output count, closes induction. At exit all wires selected:
    Z_ℓ≤2·4^(8m+2) ℓ (u s²)^ℓ.                           (7)
This reconstructs the credited Go cone estimate.

For parameter region ν≥ν0>0 fixed absolute, compactness gives uniform rate in (7): allowed (u,b) set by (1) and u≤1−ν0 compact, fixed-point λ_*=u s_*² continuous since denominator≥ν0, strictly<1 throughout (u=0 trivial). Uniform gap; recurrence error B2^m(16−s_*²) admits common finite m for λ≤1−gap/2, s<5/2. Thus (5) absolute rate away from ν=0.

## 5. Tagged support refinement for weak noise

We strengthen weak-ν suffix estimate by tracking actual descendant support, not only possible reachable count.

In positive Schrödinger support paths for (4), mark initial occupied subset T0=S∩A≠∅. At any gate with tagged input (at least one), mark ALL nonempty output support chosen by heatbath. Other gates output no tags. Following noise leaves tagged sites occupied (retention u>0, no identity death); births on other formerly empty sites untagged. Tags swallow background on any shared pair. Thus tag set T_k stays nonempty and within central reach A_k. Its sampled Haar support probabilities independent of background because any tagged gate necessarily active, same heatbath law regardless its other site's occupancy; tag process exactly no-deletion heatbath on alternating chain from T0. Each original support path has unique tag genealogy. Fix T0 and tag trajectory; factor out product of marked gates' heatbath probabilities, leaving nonnegative conditional background path weights (initial tag factor3^|T0| included), all noise weights and unmarked gate probabilities. Summing these conditional weights with tag path law and T0 choices exactly reconstructs Z_ℓ.

Define G_k(J) conditional background profile after row k, summing untagged occupied supports contained selected J⊆currently untagged sites. Let g_k^{tag} count tagged gates with exactly one tagged INPUT (at most one untagged input swallowed). Induct
    G_k(J)≤ C_0 (∏_(h≤k) u^|T_h| s^g_h^{tag}) ∏_(i∈J) f_i,       (8)
C0=9·4^(4m+2). Initially first-row background weights independently1/3 outside A, A\T0 forced empty, tag factor≤9; all initial factors1 covered. Newly entering wires background independent initial, factor4 on selected ones, no tag reaches outer new wires because margin≥1. Untagged gates ordinary positive profile factor estimate. At tagged gate, after factoring its specified heatbath choice all occupied outputs tagged and all others identity. Background of every untagged input swallowed, so include ALL untagged input sites in previous background profile subset, regardless selected outputs; costs at most s if one,1 if none, since tagged gate central and prior input factors≤s. If j untagged outputs selected (0 or1), noise birth/no-birth weight g^j≤s^j covers assigned output factors; unselected untagged must remain identity; tagged output count q≥1 contributes u^q. This is exact conditional transfer: marked output support independent input background, so unrestricted swallowed-input sum valid. Relative to output assigned factors extra≤u^q s^{1_{one tagged input}}. Entire row disjoint gates, previous RHS product-profile bound permits multiplying these per-gate inequalities over expansion of untagged choices; no actual background independence needed. Summing q across gates and indicators gives (8). At exit select all untagged outputs, product factors≤s^(2ℓ)4^(4m). Also g_k^{tag}≤|T_k| since every tagged gate outputs≥1 tag. Sum over at most3 T0 choices and no-death tag path law:
    Z_ℓ≤ C_1 s^(2ℓ) max_(nonempty T0⊆A)
               E [(us)^(Σ_(k=1)^ℓ |T_k|)],                       (9)
C1=3 C0 4^(4m). This conditional profile bound contains actual tag area.

## 6. Elementary no-deletion support growth and absolute suffix rate

No-death heatbath from singleton on infinite alternating chain has exact conditional interior law: given occupied left/right endpoints, every strictly interior site independently occupied probability3/4, exterior empty. Induct: if endpoints in same gate, outputs interval ≤2, no interior. Else front gates distinct; every gate strictly between has independent Bernoulli(3/4) inputs, empty probability1/16, nonempty conditional distribution exactly heatbath 1/5,1/5,3/5, so output remains product Bernoulli(3/4). Each front gate deterministically active, its outer output occupied probability4/5, conditional on outer occupied inner occupied probability3/4; if outer empty inner necessarily occupied and exterior outer absent. Thus conditional new endpoints all interior sites iid Bernoulli(3/4), regardless previous endpoints. Independent gates preserve independence; mixing previous endpoint values preserves same law.

Let D_j distance between gate centers containing current endpoints for next row, starting0. If distinct, each endpoint chooses outward wire probability4/5 independently; next shifted matching center moves outward1 or inward1. D increment sum two ±1 with plus probability4/5; at D=2 both inward gives0 nonnegative. If same gate, both outputs occupied probability3/5 gives next centers distance2, otherwise0. Thus D dominates reflected walk W0=0, W_(j+1)=max(0,W_j+ξ_j), ξ iid sum two ±1 with plus probability3/4. At distinct gates true increments dominate; at D=0 true split .6≥.75²; comparison transition monotone in location, gives induction coupling. W_j≥Σξ_i, Eξ=1, bounded; Hoeffding gives Pr(D_j<j/2)≤e^-c j. Endpoint distance differs by at most1 from center distance. Conditional interior product and Chernoff imply Pr(|T_j|<c'j)≤C e^-cj. Union over second half of L-step block shows area Σ_(j=1)^L |T_j|≥c1 L² except probability≤C2 e^-c2 L, absolute constants. Heatbath process attractive under set inclusion using same active-pair choices; arbitrary nonempty starting tag support dominates singleton, including either matching phase. Thus for fixed ζ=us<1 all-start weighted L-block upper
    E ζ^area ≤ C2 e^-c2 L+exp[−(−lnζ)c1 L²].
Choose finite L noise-dependent so ≤e^-c_* L, with absolute c_*>0 (L≥constant/(−lnζ), large enough absolute). Iterate blocks, tag never extinct, get E ζ^(Σ|T_j|)≤e^(c_*L)e^-c_*ℓ. Tag cone contains all reachable support, so infinite-chain law applies without boundary truncation. By (9),
    Z_ℓ≤K_N exp[−(c_*−2lns)ℓ].
For small fixed ν choose margin with s²≤1+4ν, then 2lns≤4ν. Choose absolute ν0>0 sufficiently small 4ν0≤c_*/2. This proves absolute rate (5) for all weak ν≤ν0. Combined with Section4 compact region, (5) holds for every fixed nonunitary nonreplacement channel. No percolation theorem required.

## 7. Kadison–Schwarz local prefix and harmonic support resolution

We need a uniform complete local reduced-channel estimate at longer prefix depth t, including circuit-dependent probes. First derive absolute total squared coefficient decay from (5). Fix ANY output Pauli P on full circuit Φ_t and first matching pair A, reorder its enlarged forward cone as Section3 (requires n>2t+4m_N+O(1)). Factor P=P_I⊗P_Ic. Then
    (id−D_A)† Φ_t†(P)=Λ_A†(L_(P_I)⊗P_Ic)
since D_A commutes outside. Λ_A† unital CP, Kadison–Schwarz for Hermitian operator and P_Ic²=I gives
    ||(id−D_A)† Φ_t†(P)||_(2,τ_n)²
       ≤Tr[Λ_A(τ_n)_I L_(P_I)²]≤Tr[Λ_A(τ_n)_I Q_C].
Prep marginal from τ/outside independent inside gates. E Q_C=Z_t I, so expected pair derivative HS²≤Z_t.

If P supported on contiguous interval of k≤t output sites, Heisenberg Φ_t†(P) supported on backward interval width M'≤k+2t≤3t. Expand Φ_t†(P)=Σ_Q v_Q Q. Derivative id−D_A removes exactly labels trivial on pair A; summing squared normalized HS over all first matching pairs intersecting backward interval counts every nonidentity coefficient at least once (full matching), ≤3t pairs. Thus
    Σ_(Q≠I) E v_Q² ≤3t Z_t ≤exp(−c_z t/2)             (10)
for t beyond channel-only onset.

Second, retain size-specific damping. Heisenberg support path after first full twirl has exact positive transition after each next noise+twirl with row mass r^|S| by Section2; initial step mass≤1, empty absorbing. Normalize row by r^|S| to stochastic. Final support nonempty weight w implies each preceding step nonempty and every final site descended from occupied earlier site within radius j after j steps (no birth from I, pair range1). Hence sum of occupied counts before paid t−1 steps ≥max(t−1,w H_t), H_t=Σ_(j=1)^(t−1)1/(2j+1)→∞. Summing normalized path probabilities ≤1 yields
    Σ_(|supp Q|=w) E v_Q² ≤exp(−a w H_t), a=−ln r>0.
Combine min with (10). Cauchy-Schwarz/Jensen over final labels:
    E Σ_(Q≠I)|v_Q| ≤Σ_(w=1)^M' sqrt[binom(M',w)3^w exp(−max(c_z t/2,a w H_t))].
Choose absolute small δ>0 such that δ ln(9euler/δ)≤c_z/4. For w≤δ t, log count≤w ln(9euler t/w)≤c_z t/4, summand≤e^-c_z t/8. For w>δt count≤4^(3t); harmonic term aδ H_t eventually≥3ln4+c_z/4 at fixed a, same upper. Thus E Σ|v_Q| ≤3t e^-c_z t/8 after noise-only onset. This is not uniform when a→0 with t.

For reduced output channel Ψ_J=Tr_Jc Φ_t on any contiguous k≤t interval, actual reduced baseline σ_J=Ψ_J(τ_n). For any Hermitian contraction O on J⊗external reference, expand local Paulis O=Σ_(P_J) P_J⊗O_P with op norm O_P≤1 by normalized partial trace. Embed P_J identity elsewhere. Identity coefficient contributes zero; Φ_t†(P_J)−Tr[σ_J P_J]I exactly its nonidentity part. For every realized circuit
    ||[(Ψ_J†−R_σJ†)⊗id](O)||op
       ≤ Σ_(P_J≠I) Σ_(Q≠I)|v_Q(P_J)|.
RHS independent O/ref, so trace norm duality and channel discrimination characterize diamond (sup density probes for HP differences). Therefore e_J(t)=||Ψ_J−R_σJ||diamond obeys expectation
    E e_J(t) ≤3t 4^k exp(−c_loc t), c_loc=c_z/8,           (11)
absolute c_loc and noise-only onset, for k≤t and enlarged forward cone fitting. This uniform complete local estimate uses actual Haar reset structure in (10), not marginal→global inference.

## 8. Deterministic reset bound with arbitrary reference

For cone F_C and arbitrary density ρ on I⊗R (R can include all other output wires and external reference, no dimension bound), let Y=[F_C(id−D_A)⊗id](ρ). For any Hermitian contraction O=Σ_P P⊗O_P on I⊗R, each O_P Hermitian and Pauli orthogonality gives
    Σ_P O_P²=2^-M Tr_I O²≤I_R.
State-weighted Cauchy-Schwarz:
    |Tr OY|²=|Σ_P Tr[ρ(L_P⊗O_P)]|²
       ≤[Σ_P Trρ(L_P²⊗I)] [Σ_P Trρ(I⊗O_P²)]
       ≤Tr[ρ_I Q_C].
Optimize O by trace norm duality:
    ||Y||1²≤Tr[ρ_I Q_C].                                  (12)
This is the source's exact inequality underlying Go F.2, rederived here. It holds pointwise for arbitrary probe, including chosen from same gates, no reference dimension factor. Averaging with input independent of cone yields Z_ℓ; we now need uniform sup, addressed by prior prefix.

## 9. Global all-input reset telescope after a longer randomized prefix

Take suffix length ℓ and independent prefix depth T=C0ℓ for an ABSOLUTE sufficiently large integer C0>4 chosen below. Total d0=(C0+1)ℓ. Assume n>2T+4m_N+4 to fit prefix forward cones used in (11) and suffix/prep intervals. Prefix channel Φ_T, actual σ_pre=Φ_T(τ_n). Enumerate disjoint first suffix matching pairs, insert resets sequentially at cut. For one A and any previous subset of these disjoint pair resets D_prev, consider difference
    G=Φ_suffix(id−D_A)D_prev Φ_T.
For arbitrary input density ξ_SR (may depend all gates), reorder outside suffix operations Λ_A ahead of inside; commutes D_A. Its state before cone is ρ(ξ)=[Λ_A D_prev Φ_T⊗id](ξ), cone marginal ρ_I. Define σ_I analogously from initial τ_n with no reference; sigma depends prefix and outside suffix gates only, independent inside cone draws.

The output marginal on I of Λ_A D_prev depends only on cut marginal on J=interval I expanded ℓ on each side, length k_J≤4ℓ+4m_N: outside-only ops retain original depth≤ℓ with omitted identities, Heisenberg support grows ≤1 per row; D_prev product local replacements adds no range. Thus exact CPTP marginal map from J to I exists by filling J^c with any fixed state then running operations and tracing I^c; support causality ensures correct marginal for all actual states with arbitrary correlations. Prefix realized reduced diamond e_J from (11) therefore gives for EVERY ξ
    ||ρ_I(ξ)−σ_I||1≤e_J(prefix).
Use (12),(3), exact rearrangement:
    ||[G⊗id](ξ)||1²≤Tr[ρ_I(ξ) Q_C]
       ≤Tr[σ_I Q_C]+4·4^M e_J.
Right side independent of probe/reference, valid uniform supremum, hence squared diamond bound. Conditional on prefix and outside gates, E_C Tr σ_I Q_C=Z_ℓ. Jensen then
    E||G||diamond≤sqrt[ Z_ℓ+4·4^M E e_J]
       ≤sqrt[ K_N e^-c_zℓ +12 T 4^(M+k_J) e^-c_loc T],
where M+k_J≤6ℓ+8m_N; k_J≤T for ℓ sufficiently large fixed noise. Choose absolute C0 with c_loc C0>6ln4+c_z+1. For ℓ beyond noise-only onset, second term ≤K'_N e^-c_zℓ (fixed margin/prefactors absorbed). Thus expected diamond reset error ≤K''_N e^-c_zℓ/2, uniformly each A and previous disjoint resets. No exchange of expectation and supremum: deterministic bound precedes expectation, known restart marginal independent cone; only finite physical cone dimensions 4^M absorbed by longer prefix.

Telescope all n/2 pair resets at cut; their product D_all=complete reset to τ_n. Triangle:
    E||Φ_suffix Φ_T−Φ_suffix D_all Φ_T||diamond
       ≤(n/2) K''_N e^-c_zℓ/2.
Second channel exactly R_(Φ_suffix(τ_n)). Actual σ_d0=Φ_suffixΦ_T(τ_n) differs from Φ_suffix(τ_n) in trace norm no more than same diamond (test τ_n), so
    E[½||Φ_d0−R_σd0||diamond]≤(n/2)K''_N e^-c_zℓ/2.
For arbitrary integer depth d, let ℓ=floor(d/(C0+1)), d0=(C0+1)ℓ≤d, T=C0ℓ. If ℓ above channel-only onset and n>2C0ℓ+4m_N+4, bound at d0 and continuation for at most C0 remaining layers gives exponential-in-d upper after adjusting constants, absolute exponent c=c_z/[2(C0+1)]. This is the **fitting regime** in statement. If more layers beyond fit, only claim attained error nonincrease: for any CPTP continuation Ψ, ΨΦ−R_(ΨΦ(τ))=Ψ(Φ−R_(Φτ)), diamond contracts. At fixed noise and fixed/inverse-poly targets, choose logarithmic d above noise-only additive threshold and K_N prefactor, fitting automatically for sufficiently large n; Markov gives high probability. All absolute coefficients independent channel but onset/prefactors not.

## 10. Dense lower order uniformly arbitrary comparator

For nonreplacement u>0, fix output Pauli axis a with β0²=Σ_b B_ab²>0. Heisenberg from one output site at t=d, keep only positive second-moment paths staying singleton after each Haar. First noise contributes β0² nontrivial weight; Haar active pair has6 singleton labels out of15, so singleton mass≥(2/5)β0². At each next step conditional singleton axes uniform, noise nonidentity retention avg u (ignore identity deaths), Haar singleton fraction2/5. Thus total expected singleton final coefficient square mass≥(2/5)β0²(2u/5)^(d−1). Backward cone radius d, at most3(2d+1) possible singleton input Pauli labels. Choose deterministic one attaining at least this mean divided by count, for each selected output site i. Let δ_i actual Heisenberg coefficient of that input label; |δ_i|≤1 because equals half output Pauli expectation difference when corresponding input site in ± eigenstate and all others τ.

Pack m≥const n/(d+1) output sites separated periodic distance>2d, so all backward cones disjoint, selected input sites/axes within corresponding cones, δ_i independent over gate draws. Let S=Σ δ_i²; E S≥const n (2u/5)^d/(d+1)^2→∞ in asserted depth regime, Var S≤E S by independence and ≤1. Thus S→∞ in probability.

Prepare fixed classical-reference state: independent fair bits B_i=±1 stored in orthogonal reference register, corresponding input local Pauli eigenstates at selected sites, τ elsewhere. System marginal τ_n. Measure chosen output Pauli at each selected output site, outcomes X_i∈±1. For fixed circuit, true pairs (B_i,X_i) independent because product conditional input and disjoint backward measurement cones (adjoint of product factors across disjoint gate supports); E[B_i X_i]=δ_i by definition. Test T=Σ δ_i B_i X_i>S/2. True mean S, Var≤S, rejection≤4/S. Under ANY replacer ω, reference bits independent fair and independent all output outcomes (which may be arbitrarily correlated); condition on X, test mean0, Var=S, false acceptance≤4/S. Thus same complete probe and realized-circuit-dependent measurement uniformly distinguish all comparators with trace distance≥1−8/S. Hence min half diamond→1 in probability. All uses second moments and spatial gate independence only.

## 11. Exact scope and credit

The proof uses independent exact second moments throughout, so includes full Haar and all independent exact unitary 2-design gates, no approximate-design error claimed. Periodic even 1D full matchings. Open even chain with idle endpoints and same noise has noise-dependent logarithmic upper in OPEN_CHAIN_SUPPLEMENT.md; absolute-coefficient refinement near open boundaries not claimed here. No higher-dimensional, long-range arbitrary schedule, correlated gates, or optimal cutoff profile. Uniform noise-approaching-zero claim explicitly excluded: margin, tag block, harmonic support onset and prefactor diverge, and previous deterministic weak-AD entropy converse gives counterexample to joint log-depth forgetting at γ_n≈sqrt(log n/n).

**Decisive direct prior comparison.** The December 22 Hexagon manuscript contributed by Antonio Anna Mele, *Only the last O(log n) layers matter: Polynomial-time classical simulation of random quantum circuit sampling with non-unital noise in 1D and beyond*, v2 (https://hexagonmath.org/pdf/2612.03973v2 ; not an arXiv identifier), Theorem 1 Eq.(1) and Appendix D Eqs.(D9)–(D14) bound E sup_σ ½||Ψ_m−R_(Ψ_m(σ))||diamond≤min(1,n exp[−p m/(96 b_cover)]) for independent exact two-design gates, arbitrary connectivity with each site covered every b_cover consecutive layers, and noise on all sites or gate outputs; p=1−||B||F²/3 equals our ν. This strictly covers our base fixed-noise logarithmic conclusion and stronger uniformity in restart/architecture, with explicit finite-size decay. It uses reverse relative-entropy contraction and prefix hypercontractive moment growth, not our cone proof. Its Appendix E Proposition E.1 also improves lattice weak-noise dependence for edge coverage to sufficient depth C_{D,q,b}[p^−1 ln(2+np)+max(1,(np)^−1 ln(1/(εδ)))]. At fixed p, both stated bounds have leading log n coefficient proportional to 1/p, whereas our candidate narrower 1D full-pair result has an absolute leading coefficient after channel-dependent transients. The prior's uniform finite-size/vanishing-noise statements and broader architectures are stronger on other axes; our result does not subsume them. No absolute fixed-p asymptotic coefficient was located in that manuscript.

For lower bounds, Mele-contributed Theorem 4(i), Appendix G Theorem G.1 Eq.(G1), already proves trace distance of two fixed product inputs tends to1 using disjoint backward cones, with lattice lower coefficient any c'<1/ln(1/a), a=||B||F²/(q⁴−1)=u/5 for qubits, under every-site gate coverage. Our full-pair narrower architecture improves the singleton retention factor to 2u/5 by counting both sites' singleton paths, and uses a classical-reference bit ensemble/test to force minimum half diamond→1 for every arbitrary correlated replacer (two-input distance alone implies only min≥1/2). Credit the disjoint-cone amplification mechanism to that primary prior, which also credits Kastoryano–Reeb–Wolf. Neither result gives the exact optimal cutoff.

Go et al Appendix F fixed-input independent-gate complete reset estimate and cone profile credited in Sections3,4,8; their Cor2 measured prefix forgetting assumes small bias n b²≤g log n and circuit-independent inputs, their Thm5(i) sampling fixed product input on 1D uses reset approximation, not uniform complete channel diamond. Our independent proof uses conditional cone positivity and longer prefix to control supremum, tagged genealogical population area to strengthen suffix rate, Kadison–Schwarz to strengthen local prefix, and all-pair reset telescope. Candidate distinction after prior audit is the universal fixed-noise asymptotic coefficient plus strengthened reference-complete lower, not discovery of logarithmic-order forgetting itself. Historical novelty remains unconfirmed beyond identified primary comparisons; no claim of formal verification or publication. AI-assisted research and writing.
