**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections 1–4 independently mathematically audited PASS. Symmetric quantum common-erasure enhancement, squashed-entanglement hybrid, and explicit strict d=8 fixed-depth converse comparison. All diverging-horizon upper only; no matching lower, complete Lean formalization or exponential passive lifetime claim. A separate qubit strengthening follows in its own supplement.

# Symmetric quantum common-erasure refinement: squashed-entanglement hybrid and strict improvement

Extends the audited overlapping rank-one refinement converse overlap_rankone_refinement_converse.md and strict E_F hybrid teleportation_hybrid_scattered_converse.md. Ordinary finite-d Haar brickwork, full efficient fine records and record-adaptive terminal erasures; arbitrary CPTP encoder. This is a stronger converse and concrete strict fixed-depth example, not exact scattered capacity or exponential passive memory.

## 1. Exact symmetric enhancement and concave functional

For normalized posterior σ on physical Q, choose disjoint A,X,Y with |A|+|X|, |A|+|Y|≤m. Common erased A in both coin attacks, X/Y ordinary separately, C=Q\(A∪X∪Y). Choose any finite-dimensional isometry V:A→J_B⊗J_E with the two J spaces canonically identical and Swap V=V (image in symmetric subspace). Apply V to common erased A in enhanced channel; give J_B to Bob, discard J_E. Tracing J_B recovers original discard of A exactly for all states/reference. The rest of actual attack is unchanged: independent fair coin c=0 keeps C,Y,J_B and erases ordinary X, c=1 keeps C,X,J_B and erases ordinary Y. Bob receives original y,c, complement copies y,c, contains J_E and ordinary erased tensor, because fine original map is single Kraus and V isometry. There is exact degrading channel: trace out C, keep other ordinary set, identify J_B as J_E, flip c. For any input/reference and fixed prior record, symmetry guarantees joint J_B/rest marginal equals J_E/rest under identification, so this reproduces complementary channel, not just its spectrum. No assertion original overlapping coin channel is degradable.

For σ, let σ^V on CXYJ_BJ_E. At mixed input Choi pure branch, coin average physical coherent info of enhanced channel is
g_V(σ)=[S(CYJ_B)−S(XJ_E)+S(CXJ_B)−S(YJ_E)]/2
       =[S(C|XJ_B)+S(C|YJ_B)]/2,
by symmetry. Nonnegative by weak monotonicity on disjoint XJ_B and YJ_E, and upper ≤S(C)≤L log₂d. Fixed V and pattern give concave function of σ by conditional entropy concavity. Inf over all legal patterns and finite symmetric V gives a concave nonnegative functional G_m^sym(σ). It is ≤previous rank-one G_m because any rank-one POVM M_j=|a_j><a_j| is realized by symmetric isometry V=Σ_j |j>_B|j>_E<a_j|; then J_B classical register and conditional entropies average previous objective. Measurable approximate minimizers suffice: for each finite dimension isometry space closed compact symmetric subset, objective continuous; use countable dense nets over all finite dimensions and patterns, select first achieving inf+slack. Thus gauge-invariant selection depending solely on mixed-input σ_y is Borel, independent arbitrary encoder. Finite-dimensional enhancement may vary with y but pad/cq direct sum, degrading exact branchwise; one can restrict to bounded dimension for each L by using sufficiently large finite cutoff in dimension that expected π objective approaches inf (monotone bounded convergence) and approximate minimizers there.

Exactly as disjoint/overlap proof: fixed π-selected policy and V give enhanced degradable flagged channel. First-full-matching product input Weyl absorbed by right multiplication of Haar gates, relabel y, leaves σ_y and selections unchanged. Coherent information concave by degradation, max at π via twirl. Arbitrary CPTP encoder logical Ic≤physical input Ic by degradation + weak monotonicity on encoder purifying register. Reliable original code for the two legal deterministic policies works for coin mixture and enhanced channel by discarding J_B. Logical reference continuity yields
log₂K≤E_π G_m^sym(σ_y)+o(L).
As usual continuous y conditional entropies only; no differential entropy subtraction. No inaccessible quantum environment beyond known erasure and enhancement in ordinary efficient branch; encoder environment explicitly handled.

Recent-window Jensen holds for all T≥w: conditional mean given last fixed w labels is actual mixed-input w-window posterior (unital earlier average, independent later controls), so E G_m^sym(σ_{L,T})≤E G_m^sym(σ_{L,w}). This is a stronger all-horizon upper than previous rank-one functional.

## 2. Special mode equals squashed entanglement, not E_F or a PPT assumption

For special segment with X=Y=empty, common erased A, retained C, pure original reference/physical ψ_{RAC}. The specialized inf of symmetric-enhanced Ic is exactly squashed entanglement E_sq(R:C):
inf_{symmetric V:A→J_BJ_E} S(C|J_B) = E_sq(R:C)= (1/2) inf_{extensions ρ_RCE'} I(R:C|E').
Indeed post-isometry pure R C J_B J_E has
I(R:C|J_B)=S(C|J_B)+S(C|J_E)=2 S(C|J_B).
Thus each symmetric V gives allowed extension with half CMI equal objective, so ≥E_sq. Conversely any finite-dimensional extension of ρ_RC is obtained from a channel on its purifier A, with Stinespring isometry U:A→E'F; this follows Uhlmann/Stinespring. Pad E',F to same finite space J0. Construct symmetric isometry
V_sym |ψ> = [ |0>_{Bflag}|1>_{Eflag}⊗U|ψ> + |1>_{Bflag}|0>_{Eflag}⊗Swap U|ψ> ]/√2,
where J_B=flag⊗J0 and J_E likewise, with fixed embeddings of E',F. Orthogonal flags make V isometric, swap exchanges two summands exactly. Conditional on Bob flag, J_B contains E' or F with equal weight, because tracing E flag kills cross terms. Hence S(C|J_B)=[S(C|E')+S(C|F)]/2=(1/2)I(R:C|E') for pure R C E' F. Inf gives reverse. Standard finite-dimensional definition of E_sq uses inf over finite ancillary dimensions; countable approximations as above. Pure classical decomposition squashing yields E_sq≤E_F.

Thus in the fixed-depth renewal scalar hybrid resource replace special payoff
e_X^F(A)=Sσ_X−E_F(R_X:X\A)
by e_X^sq(A)=Sσ_X−E_sq(R_X:X\A)≥e_X^F(A).
Define H_X^sq(k)=max(W_X(k), max_{2|A|≤k} e_X^sq(A)), k=0,...,2s, saturated at k≥s via ordinary complementary split, and normalized stochastic budget value H_t^sq(b). Product symmetric isometries over chosen special segments form an admissible symmetric isometry across common erased union, ordinary disjoint pairs unchanged. Conditional entropy additivity gives G_m^sym(σ)≤Sσ−Opt_hybrid,sq(y,m), with near-optimal finite V. Same scalar knapsack orientation/strict budget slack and renewal LLN (all rewards bounded O(s), no E_sq per-site Lipschitz required) yield
C_scatter,t(δ) ≤ h_t−H_t^sq(2δ) ≤ h_t−H_t^F(2δ),
and by recent-window Jensen
C_scatter(δ)≤inf_{w fixed} [h_w−H_w^sq(2δ)]
for every diverging deterministic terminal horizon (upper only, no need T=oL).
No use of an invalid claim that PPT states cannot activate; enhancement itself is degradable even when original special residual entangled.

## 3. Explicit strict local dual gap over E_F hybrid

Use d=8. Reference R and logical B are d-dimensional, A1,A2 two physical d-sites. Let
|P>=|Φ_d>_{R A1}|Φ_d>_{B A2}, |Q>=|Φ_d>_{R A2}|Φ_d>_{B A1},
|Ψ>=(|P>−|Q>)/sqrt(2(1−1/d)).
They have overlap 1/d. Direct tracing gives ρ_R=π_d, ρ_RB=(I−Swap)/(d(d−1)), normalized projector onto antisymmetric subspace with rank d(d−1)/2, entropy log₂[d(d−1)/2]. Each ρ_RA_i equals
[(1−2/d) Φ_d + π_d⊗π_d]/[2(1−1/d)],
because cross term traced other two systems is Φ_d/d. At d=8 its eigenvalues are 7/16 once and 1/112 on remaining 63. Thus I(R:A_i)=6−S(ρ_RA_i)<2: indeed S=(7/16)log₂(16/7)+(9/16)log₂112 > (7/16)*1+(9/16)*6.5>4, since 112²>2^13. Pure-state duality gives I(R:A1A2)=2S(R)−I(R:B)=6−log₂(16/7), hence half <2.5 because 16/7>2.

E_F(ρ_RB)=1 bit exactly. Any unit vector in antisymmetric subspace has squared overlap with every product vector u⊗v at most ||P_- u⊗v||²=(1−|<u,v>|²)/2≤1/2, so largest Schmidt probability≤1/2 and pure entropy≥1. Every pure decomposition of positive state supported there consists of supported vectors. Uniform basis of pairwise singlets gives upper1. In contrast E_sq(ρ_RB)≤log₂(5/4): take extension of R,B by three additional d-particles as normalized projector onto totally antisymmetric wedge^5 C^8. Marginal on any j chosen particles is normalized wedge^j projector (by uniform Slater determinant basis and tracing; each j-subset occurs equally), entropy log₂ binom(8,j). Thus CMI between first two conditioned on other three equals
2 log₂ binom(8,4)−log₂ binom(8,3)−log₂ binom(8,5)=log₂(25/16),
giving half log₂(5/4). These are standard antisymmetric-state entanglement facts; explicit derivations above avoid unproved numeric measure assertions.

Encode logical B isometrically into 125 physical d=8 sites using tensor product of three qubit triple-concatenated [[5,1,3]] codes, grouping one qubit from each code at each d-site. Distance≥3³=27, so erasure of ≤26 physical d-sites is exactly correctable, and their marginal channel on B constant even with arbitrary R,A correlations. Standard base code stabilizers/syndrome proof and explicit encoding circuit are included in monitor_insertion_nonmonotonicity.md. Triple concatenation uses same logical representatives recursively; correction by distance argument. Add pure buffers as needed. Physical posterior entropy Sσ=3 bits.

For ordinary erased subset E with at most 26 B sites, its R mutual info is that of included A_i only, since erased B marginal exactly independent of logical input and all references. For disjoint pair with total physical cost k≤26, either one side includes both A sites and other none (half-sum≤I(R:A1A2)/2<2.5), or one A per side (half-sum≤I(R:A1)<2), or fewer A. Pure buffers irrelevant; no B contribution. Thus W_X(k)<2.5 for 1≤k≤26; W_X(0)=0.
For any special single erased set counted total cost k≤26 (so in particular ≤26 B erasures), from retained B physical subsystem can apply exact code recovery to logical B, discard any retained A. This Bob-side CPTP map gives ρ_RB antisymmetric. By E_F monotonicity under Bob local operation, residual E_F≥1, so old special payoff≤2. Hence H_X^F(k)≤2.5 for k≤26 (strict below at witness), while H_X^F(k)≤3 globally.

Erase both A sites as special common set, total cost k=4, retained all B. New special payoff≥3−log₂(5/4). Choose dual multiplier u0=1/32 bits per counted site. Then
max_k [H_X^sq(k)−u0 k] ≥ 3−log₂(5/4)−1/8 > 61/24 > 2.5,
using (5/4)^3<2. Old dual max≤2.5 for k≤26, and for k≥27≤3−27/32<2.5. Thus strict exact local gap >1/24. This is stronger than E_F hybrid, not just ordinary disjoint pairs.

## 4. Reachability and strict global fixed-depth rate upper

Take renewal segment length 130 (65 first-matching cells): two outer persistently monitored endpoints, 2 interior A sites, 125 interior code B sites, one extra pure interior buffer. Choose first-layer mask monitoring every site except one interior logical d-carrier, all zero outcomes, leaving physical π_d on carrier and pure others (initial unitary leaves π invariant; reference has effective d-dimensional purification up to isometry). Subsequently monitor only outer endpoints, no interior monitors, so all internal candidate pairs are noncuts. Choose target internal gates implementing an isometric preparation of |Ψ> from logical input with pure ancillas (exists since R marginal π_d), followed by fixed triple-concatenated B encoder. Use arbitrary finite adjacent two-qudit gates and SWAP routing; any finite unitary on finite carriers can be approximated arbitrarily closely by such universal gates, and alternating matching idles allow schedule. Outer endpoint-involving gates target identity, crossing reset outcomes choose zero. Pad identity layers for any sufficiently large fixed t. Exact ideal target mask/outcome transcript positive at targets; Haar neighborhoods of finite target controls yield positive actual segment-law Born probability, normalized pure branch close to witness. Need not realize exact target Haar gates.

On fixed segment dimension, ordinary entropy/MI and E_F continuous, so old max local dual remains close to witness. New lower persists using the explicit finite squashing isometry that realizes wedge extension (or its symmetric enhancement) at witness, and continuity of its conditional entropies for near pure branches; no continuity of an optimizing unbounded ancillary dimension needed. Choose neighborhoods so strict gap bounded below, e.g. 1/48. Everywhere else H^sq≥H^F pointwise. Thus expected local dual maxima (normalized by Es) strictly differ for all fixed p∈(0,1) and sufficiently large fixed depth t on d=8.

Let k*(X) measurable maximizing H_X^sq(k)−u0 k (finite k; E_sq measurable via inf continuous finite-dimensional squashing channels). Set b=E k*/E s. Because H saturated at s and u0>0, k*≤s. On witness event local max positive and k*<s (s=130, payoff near3, s penalty130/32>4), so 0<b<1. This feasible kernel attains
H_t^sq(b)=u0 b+E max_k(H_X^sq(k)−u0k)/E s
by matching dual upper. Old H_t^F(b)≤same expression with H^F, strictly smaller. Consequently at δ=b/2∈(0,1/2), and by continuity interior neighborhood, h_t−H_t^sq(2δ) is strictly stronger upper than h_t−H_t^F(2δ). The gap may be tiny; no matching lower. This is a strict global bound comparison for actual fixed-depth qudit Haar, not only a statewise witness. Strict late-depth inf comparison not claimed.

Prior established concepts: squashed entanglement definition (Christandl–Winter, J. Math. Phys. 45, 829, 2004, arXiv:quant-ph/0308088), antisymmetric-state extensions (Christandl–Schuch–Winter, Commun. Math. Phys. 311, 397–422, 2012, arXiv:0910.4151), symmetric extensions and degradable channels. Novelty of the symmetric common-erasure enhancement and strict actual renewal witness needs external review. Independent mathematical proof audit passed. No passive phase closure.

## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

