# Reference-complete information-spectrum theorem for arbitrary local exact two-design gates

December 28, 2026. Candidate major extension of the isolated-history Clifford theorem: arbitrary independent local exact unitary 2-design gates (including native local Haar), arbitrary interleaved deterministic stochastic Pauli noise, arbitrary finite physical depth, no temporal isolation assumption. The actual complete diamond upper is proved by a Choi operator-cap recursion and CP domination, NOT inferred from Choi trace distance. Polynomially many coarse occupancy/information patterns cost only O(K ln n) bits of fluctuation-scale resolution. Scope requires sufficiently small per-row expected fault mass and polynomial total expected count; includes all ultraweak multi-scale and hybrid Gaussian/Possion examples.

## 1. Statement and precise hypotheses

Let n qubits, D=2^n, q=D²=4^n. Connected graph with deterministic partial matching schedule, every edge used in each b consecutive layers for fixed b. Every active pair gate independent with arbitrary exact unitary 2-design law, not necessarily Haar or Clifford; idle sites allowed. After each physical layer at each site-time ℓ apply deterministic stochastic local Pauli distribution r_ℓ on {I,X,Y,Z}, scalar independent choices across all ℓ and independent gates. Let p_ℓ=1−r_ℓ(I), and define physical history probability w(H)=Π r_ℓ(chosen mark), information I(H)=−ln w(H), count K(H) nonidentity events. Ignore zero probability histories. All channels unital.

Assume for a fixed finite A≥0,

    μ_n = Σ_ℓ p_ℓ ≤ n^A,
    max_physical_row Σ_(ℓ in row) p_ℓ ≤ (1/2) n^(−A−2).

Set deterministic K_n with Pr[K(H)>K_n]→0, and information margin m_n such that

    m_n→∞,     (K_n+1) ln n = o(m_n),     m_n≤n ln4.

Then the actual random circuit has the spectrum sandwich

    δ_min ≥ Pr[I(H)≤ln q−m_n] − o(1)       pointwise gates,
    E_gates δ_τ ≤ Pr[I(H)<ln q+m_n] + o(1).

Here δ_min is minimum half diamond to any replacement, δ_restart actual restart, δτ maximally mixed replacement; δ_restart=δτ exactly and δ_min≤δτ. Consequently if Pr[|I(H)−ln q|≤m_n]→0, all three equal Pr[I(H)<ln q]+o_p(1). At scale w_n≤O(n) with (K_n+1)ln n=o(w_n), if appropriately normalized information has a continuous threshold limit, choose m_n=o(w_n) satisfying above. Arbitrary mixed scales, rare macroscopic fluctuations and resonances allowed. These hypotheses are sufficient, not claimed necessary; in particular polynomial-noise entropy location with K≈n/ln n is outside this specific spectrum-resolution condition. This theorem does not assume independent propagated errors or approximate full global Haar unitary distribution.

## 2. Fresh-gap conditional mean on normalized Choi inputs, including reference

Let J any normalized Choi state of a TP channel, possibly arbitrary correlations between output A and reference R, fixed independently of a fresh gate interval. Its R marginal is τ_R=I_R/D. Let Rcap≥||J||∞. Within a bin of ideal gate layers define W_{j,ℓ,g}=U_j† P_{ℓ,g} U_j, where U_j product from bin start through row j, P_{ℓ,g} nonidentity local Pauli at site ℓ. Each W a unitary. Condition on all earlier gate layers up to time j_prev within bin; assume j−j_prev≥L=ceil(C_b n) and C_b large enough. Write U_j=V U_prev, V fresh independent stretch. The second-moment covariance of V† P V in normalized global Pauli operator basis is exactly diagonal after averaging fresh exact two-design gates: starting from a Pauli basis vector, each pair twirl replaces its nonidentity pair-label covariance by uniform traceless-pair covariance while leaving identity block; mixed terms absent, idle sites retain diagonality. This is the local heatbath transition on nonzero global label space. Reversed gate order and inverses preserve exact design moments and edge-coverage gap. Prior graph moment-gap lemma gives every nonzero coefficient probability ≤1/(q−1)+ε_n, ε_n≤e^(−3n ln4), and identity coefficient zero because P traceless. C_b chosen fixed accordingly.

Therefore, conditional on earlier gates,

    E [(W⊗I_R) J (W†⊗I_R)]
      = Σ_(x≠0) π_x (U_prev† P_x U_prev⊗I) J (...)†
      ≤ [1/(q−1)+ε_n] Σ_(all x) (U_prev† P_x U_prev⊗I) J (...)†
      = [q/(q−1)+q ε_n] I_(AR)/q.

The inequality is Loewner, every summand PSD. Exact full Pauli twirl on A gives τ_A⊗Tr_A J=I/q because J reference marginal τ. Fixed earlier U_prev conjugation on A does not change that. Thus μ_op=(q/(q−1)+qε_n)/q is a uniform conditional matrix-mean cap, with NO extra reference factor. It applies to every deterministic site and nonidentity mark, as well as any deterministic convex mixture of these at the sampled row. Each sample PSD cap Rcap. This uses only exact 2-design second moments and prior local graph gap, not higher-design assumptions.

## 3. Weighted one-fault bin operator-cap lemma

Consider one consecutive bin of ideal gate layers, independent of incoming J. Condition the physical bin to have precisely one fault with deterministic arbitrary location/mark distribution π_{ℓ,g}; it may be concentrated on any subset of rows/sites/marks, but independent of gates. Let ω_j total row probability, ω_max=max_j ω_j>0, Σ_jω_j=1. Conditional one-fault channel in bin input frame is Σ π Ad_{W_{j,ℓ,g}}, followed by the ideal full-bin unitary. Hence its outgoing normalized Choi cap equals that of

    Y=Σ_j ω_j X_j,

where X_j is conditional within-row convex mixture of (W⊗I)J(W†⊗I), each PSD cap Rcap. Zero weight rows ignored. For any two sampled rows separated ≥L, the conditional mean of later X_j given gates through previous row obeys μ_op I by section 2.

Discard rows j<L (relative to bin start), total scalar cap cost≤Rcap L ω_max. Partition remaining rows into L residue classes modulo L, sort each chronologically. Within one residue, successive positive-weight rows separated≥L, first≥L, so fresh conditional mean holds. For δ∈(0,1), set θ=δ/(Rcap ω_max). For sample ω_j X_j, scalar functional calculus gives

    E[e^(θ ω_j X_j)|past]
      ≤ I + [e^(θ ω_j Rcap)−1] E X_j/Rcap
      ≤ exp[(1+δ) θ ω_j μ_op] I,

using e^x−1≤(1+δ)x for 0≤x≤δ≤1. Iterate Golden–Thompson conditional trace mgf: for Hermitian accumulated sum S past-measurable,

    E Tr exp(θ S + θ ω_j X_j)
       ≤ E Tr [exp(θ S) E(exp(θ ω_j X_j)|past)]
       ≤ exp[(1+δ)θ ω_j μ_op] E Tr exp(θ S).

Thus for residue sum S_r with total weight s_r, E Tr exp(θ S_r)≤q exp[(1+δ)θ μ_op s_r]. Markov spectral tail gives

    Pr[λ_max S_r > (1+δ) μ_op s_r + C Rcap ω_max n/δ]
       ≤ q exp(−C n),

choose C sufficiently large (ln q=n ln4). Union over L=O(n) residues yields failure exp(−Ω(n)). On success sum their scalar Loewner caps and add discarded rows:

    ||Y||∞ ≤ (1+δ) μ_op + C' Rcap n L ω_max/δ.       (A)

This is uniform in arbitrary fixed incoming TP Choi J, arbitrary deterministic bin length (including huge or short), and weighted distribution. If bin shorter than L all rows discarded, same bound holds trivially because L ω_max≥1. No issue with conditioning random incoming J: condition all prior bin gates, it is fixed. End ideal-bin unitary preserves cap. Every conditional bin channel is TP and unital, so reference marginal τ preserved and cap never increases even if bound (A) not useful.

Take δ=1/n. Since L=O(n), coefficient C'nL/δ=O(n³). Thus if individual eligible conditional location/mark probabilities≤r, row ω_max≤3n r, giving

    R_new ≤ A_n/q + C'' n^4 r Rcap,      A_n=(1+1/n)(q/(q−1)+qε_n)=1+o(1),

with failure exp(−Ωn), uniform. This is a genuine dimension-sensitive CP cap, not just a scalar collision bound.

## 4. Independent time bins and coarse physical information patterns

Set ε=n^(−A−2). Deterministically partition physical rows into consecutive bins greedily with sum of p_ℓ in each ≤ε, add rows until next would exceed. Every row ≤ε/2 by hypothesis, so each completed nonfinal nonempty bin has mass≥ε/2, total B≤2μ_n/ε+1≤polynomial n. Arbitrarily many zero-mass physical rows may be included in neighboring bins; actual depth irrelevant. Probability any bin contains ≥2 faults ≤Σ_bins (μ_bin²/2)≤ε μ_n/2=o(1), by independent scalar pair union.

Condition on occupancy pattern of bins 0 or1 (ignore multi-hit histories, total mass o(1)). All bins independent. In an occupied bin, conditioned exactly one fault, its location/mark probabilities are explicitly

    π_{ℓ,g} = [r_ℓ(g)/r_ℓ(I)] / Σ_(ℓ',g'≠I in bin) r_(ℓ')(g')/r_(ℓ')(I),

for g≠I. Identity probabilities positive by small row bound; zero marks omitted. Define raw within-bin surprisal j_{ℓ,g}=−ln π_{ℓ,g}≥0. Further partition possible locations/marks into integer width-1 surprisal classes: class a has a≤j<a+1 for integers a∈[0,H−1], and one tail class a=H with j≥H, where H=ceil(3 ln q). Number M_class=H+1=O(n). If class mass w_a>0, conditioned class location/mark distribution π/w_a has each probability≤e^(-a)/w_a.

A coarse pattern P specifies all occupied bins and their selected classes, and all other bins zero faults. Its physical scalar probability w(P) is product of occupancy probabilities and conditional class probabilities (no multi-hit patterns here). Conditional on P, bin location/mark choices independent, individual occupied-bin distributions as above; hence channel conditioned P is EXACT composition of the independent-bin conditional CPTP unital channels, for every fixed ideal gate realization. No conditioning on gate outcomes or actual input. Empty bins exact ideal unitary. This exact factorization is the reason to coarse-condition rather than directly condition full-information light histories.

Among patterns with ≤K_n occupied bins, number ≤(K_n+1)(B M_class)^K_n, with one empty pattern if K_n=0. Thus log count≤C_0(K_n+1)ln n=o(m_n). Let pattern surprisal S_P=−ln w(P). The total probability of such patterns with S_P>m_n/8 is at most number ×e^(−m_n/8)=o(1), irrespective highly unequal class probabilities. This is a counting tail, not a uniform bound on each pattern. Together with Pr[count>K_n] and multi-hit probability, all but o(1) physical mass satisfies no multi-hit, ≤K_n occupied, and S_P≤m_n/8.

For history H in pattern P, exact factorization gives

    I(H)=S_P + Σ_(occupied bins i) [j_(ℓ_i,g_i) + ln w_(a_i)],

where w_(a_i) conditional class mass in that bin. Each summand conditional location surprisal nonnegative. Moreover −ln w_(a_i)≤S_P because all occupancy/class probability factors ≤1.

## 5. High information implies high Choi cap gain on independent pattern

For a fixed coarse pattern P with ≤K_n occupied bins, define deterministic per-bin gain

    g_i = max(0, a_i + ln w_(a_i) − C_1 ln n),

choose fixed C_1 large, e.g. 8 for the n⁴ coefficient in (A) plus constants. Call bin strong if g_i>0; for each strong bin by (A) with r=e^-a_i/w_(a_i),

    R_new ≤ A_n/q + b_i R_old,
    b_i=C'' n^4 e^(-a_i)/w_(a_i) ≤ n^-2 e^(-g_i)

for large n. Failure exp(−Ωn) conditional prior bin gates, uniform. Weak occupied bins simply use exact cap contractivity; empty bins unitary preserve cap. Start J as Bell pure cap1. On joint successful strong-bin bounds, union ≤K_n e^(-Ωn)=o(1) because K_n ln n=o(m_n≤O(n)), iterate through strong bins:

    ||J_final||∞
       ≤ A_n/[q(1−n^-2)] + Π_(strong i) b_i
       ≤ (1+o(1))/q + exp(−Σ_i g_i).              (B)

Baseline geometric, no factor growing with number of bins. Independence of fresh gate sets conditional previous bin state is exact. For every fixed pattern, this is a gate-probability estimate; no union over exponentially many patterns needed when later averaging by physical weights.

Consider any high-information history I(H)≥ln q+m_n satisfying favorable pattern surprisal/count/no-hit. If no selected tail class, each j<a+1, so

    Σ_i (a_i+ln w_(a_i))
       ≥ I(H)−S_P−K_n ≥ ln q+7 m_n/8−K_n,
    Σ_i g_i ≥ previous − C_1 K_n ln n ≥ ln q+m_n/2

for large n. If any selected tail class a=H≥3 ln q, its single gain at least 3 ln q−S_P−C_1 ln n≥ln q+m_n/2, since S_P≤m_n/8 and m_n≤ln q. Thus every such high history belongs to a deterministically good coarse pattern with Σ g_i≥ln q+m_n/2. The entire conditional channel of that pattern, not merely its high subset, has above-threshold cap (B). Let total physical mass of good patterns be s_n; then s_n≥Pr[I(H)≥ln q+m_n]−o(1).

For each good pattern, on successful gates, (B) gives normalized Choi J_final≤(1+ζ_n)I/q with ζ_n→0 uniformly patterns (e.g. O(1/n)+qε_n+e^-m_n/2). This implies COMPLETE diamond bound directly: map (1+ζ_n)Rτ−Φ_P is CP by Choi criterion, and because Φ_P TP its adjoint effect on identity is ζ_n I. Therefore its diamond norm is ζ_n (for CP map norm equals operator norm of adjoint identity; standard trace norm complete positivity), and triangle

    (1/2)||Φ_P−Rτ||_diamond ≤ ζ_n.

This is valid for arbitrary reference, no dimension factor. On failed gates trivial bound1, so expected half diamond of every good pattern o(1) uniformly. Averaging actual full channel over physical patterns (and multi-hit rest) by convexity gives E δτ≤1−s_n+o(1)≤Pr[I(H)<ln q+m_n]+o(1). Genuine full-reference upper.

## 6. Heavy history lower, arbitrary comparator, and exact spectrum

Same heavy lower as isolated-history Clifford theorem, now gate paths arbitrary unitary. Heavy histories probability w≥e^(-ln q+m_n), number≤q e^-m_n. For fixed ideal circuit, normalized Bell outputs of those pure unitary paths may not be orthogonal but their span rank≤number; let P its projector. Actual Choi mass Tr PJ≥Pr[I≤ln q−m_n], output marginal τ (all unital). For any replacement σ project Q onto output eigenspace eigenvalues>e^(m_n/2)/D. Rank Q≤D e^-m_n/2, actual J mass Q⊗I≤e^-m_n/2. Test effect P'=(I−Q⊗I)P(I−Q⊗I) has rank≤rank P, retains actual mass up to 2 e^-m_n/4 by gentle projection, and comparator mass≤e^-m_n/2. Bell lower uniform σ yields δ_min≥Pr[I≤ln q−m_n]−o(1) pointwise gates. This argument requires neither Clifford nor orthogonal Bell paths. δ_restart=δτ exactly. If threshold-window mass→0, deterministic bounds and expectation upper imply convergence in probability as in prior theorem.

## 7. Consequences and exact scope

Hybrid mesoscopic a=n^γ with γ>1/3 and any fixed compound-Poisson macro stages (or arbitrary deterministic interleaving with same independent rates) satisfy per-row bound superpolynomially, μ=O(n/a)+O(1), K_n=O(n/a), and K_n ln n=o(sqrt(n a)). Choose m_n between K_n ln n and sqrt(n a), as prior critical note. Thus exact hybrid Gaussian–compound-Poisson resonance law extends to arbitrary native local exact two-design gates (not merely Clifford), including Haar, all three complete distances. More general interleaved triangular independent rates with known information-spectrum distribution and above resolution conditions follow directly, no finite-stage requirement or temporal isolation. No use of physical-time dimension in estimates except graph moment gap L.

This theorem still requires stochastic Pauli UNITARY local errors, input-independent scalar fault histories, sufficiently small per-row fault mass, and adequate information-scale resolution. It does not establish arbitrary nonunital CPTP spectrum, fixed-strength noise, or polynomial-rate narrow critical windows. Standard Pauli twirl, Golden–Thompson matrix mgf, Choi CP order, and BHH local moment gap credited; primary prior Mele et al complete forgetting upper and Dalzell et al measured-output white noise not this exact spectrum law. Historical priority, external review and independent formal verification unconfirmed. Candidate awaiting root audit. AI-assisted research.


## Independent root audit, December 28 01:17 UTC — PASS exact scope
Fresh gap exact two-design covariance starts at one deterministic nonidentity Pauli; local pair moment twirls preserve diagonal covariance and nonidentity global subspace. Conditioning previous gate prefix gives conjugated Pauli basis, same uniform twirl, and reference TP marginal tau fixes full A-R mean exactly I/q; no reference-size penalty. Weighted samples within a residue have cap R, conditional mean μop via fresh L interval (first sampled row >=L); scalar chord bound exp(x)-1≤(1+δ)x on [0,δ] and successive Golden–Thompson trace iteration give dimension q tail. Summing all residues and early rows yields cap A/q + C n^4 r R for a one-fault bin with conditional individual mark probabilities ≤r, δ=1/n. All bin maps unital, so weak or empty bins never increase cap; geometry of baseline accumulation over strong bins correct.

Greedy finite rows mass≤ε/2 gives ≤2μ/ε+1 bins; multi-hit total≤εμ/2. Scalar conditioning occupancy then width-1 surprisal classes factors across independent bins, exact unitary channel mixture independent gates/input; no gate-conditioned selection. Number patterns with ≤K hits ≤(K+1)(B M)^K, so total S_P>m/8 negligible given (K+1)ln n=o(m). Exact I=S_P+sum(j+ln w_class); high pattern gain subtracts at most 1+Cln n per bin; tail class ≥3ln q itself strong after bounded pattern surprise. Thus every favorable high history belongs to whole pattern with sum gain≥ln q+m/2, avoiding conditioning individual total information directly. For each fixed good pattern gate failure ≤K exp(-cn), uniformly; averaging by deterministic pattern weights avoids exponential union.

Recursion starts R=1 and yields Choi Loewner upper (1+o(1))I/q, not merely small trace distance. CP map (1+ζ)Rτ−Φ has adjoint identity ζI; exact CP diamond norm ζ and triangle give half diamond≤ζ. Arbitrary replacement heavy-rank lower remains valid even nonorthogonal Bell vectors because span dimension ≤history count and actual output marginal tau. Thus full reference all-distance spectrum sandwich and anti-concentration limit proven for arbitrary independent local exact 2-design including Haar at stated row/count/information scales. Requires stochastic unitary Pauli noise and small row mass; no claim for general CPTP, fixed noise, or narrow polynomial-rate window. Primary gap and concentration standard, historical priority not confirmed.
