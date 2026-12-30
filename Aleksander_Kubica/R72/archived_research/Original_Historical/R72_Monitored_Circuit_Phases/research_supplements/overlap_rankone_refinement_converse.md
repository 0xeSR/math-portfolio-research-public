**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections 1–4 independently mathematically audited PASS. Concave overlap refinement, all-diverging-horizon recent-window upper, cooperative hierarchy upper only. No complete Lean formalization, matching capacity or passive lifetime claim.

# Unified overlapping-erasure rank-one refinement and recent-window converse

Ordinary finite-d Haar brickwork, efficient full fine record y, arbitrary CPTP initial encoder, one code uniformly reliable against every deterministic record-adaptive terminal erasure ≤m sites. This extends disjoint-pair degrading and special-segment E_F hybrid converses. No capacity equality or passive exponential theorem.

## 1. Concave single-state overlapping-pair functional

For normalized physical posterior σ on L sites, choose pairwise disjoint A,X,Y, with |A|+|X|, |A|+|Y|≤m. A is erased in both attacks, X only coin0, Y only coin1; C=remaining sites. For any rank-one POVM {M_j} on A, define p_j τ_j=Tr_A[(M_j⊗I)σ] on Q\A, normalized for p_j>0. Let
G_m(σ)= inf_{A,X,Y,rank-one POVM} Σ_j p_j [S(C|X)_{τ_j}+S(C|Y)_{τ_j}]/2.
If A empty use one identity outcome. Every conditional objective is nonnegative by weak monotonicity for disjoint X,Y,C, and ≤S(C)≤L log₂d by subadditivity. For fixed pattern/POVM, the p_j weighted conditional entropy is concave in σ by perspective of conditional entropy concavity, including zero weights by continuity. Infimum over fixed choices is concave. Thus G_m concave, nonnegative, decreasing with m.

It suffices to optimize over finite POVMs of at most dim(A)² outcomes, padded zeros (rank≤1 positive effects summing I). To see any larger finite rank-one POVM can be shortened without increasing objective, write nonzero M_j=w_j |v_j><v_j|. If >dim(A)² rays, linearly dependent in real Hermitian operator space. Perturb weights along nonzero real relation preserving ΣM_j=I, choose sign not increasing objective (linear in each weight for fixed ray, since normalized τ_j unchanged), move to first zero weight, repeat. Compactness of pieces with ≤dim(A)² effects and continuity of perspective (conditional entropy bounded) give attainment for finite-POVM inf; no continuous POVM needed. Measurable approximate optimizers via countable dense choices in each compact metric piece and deterministic first near-minimizer, with slack tending to zero; equivalently measurable exact minimizers. Gauge-selected policy depends only on σ and fixed labels, not actual encoded input. 

## 2. Exact enhanced channel and finite-size upper

Under mixed input π_D, compute normalized full fine posterior σ_y and choose minimizing triple and POVM from it. Fix this as actual adversarial protocol independent of encoded input. Coin c independent fair: erase A_y∪X_y or A_y∪Y_y respectively; both legal deterministic record-adaptive attacks. Original code reliable for both, hence fair coin mixture (visible coin). Enhance the channel for converse only by measuring common erased A_y with selected rank-one POVM and giving classical outcome j to Bob. Forgetting j recovers original mixture exactly on every input/reference (measurement of discarded subsystem, summed TP). Since original full fine y has single Kraus, further rank-one effect is a bra on A; refined pre-coin map to Q\A is still one Kraus per y,j. Thus complementary channel of enhanced mixture has only ordinary erased X or Y quantum system plus copies of y,j,c. On Bob output c=0, trace down to Y and flip c→1; c=1 trace down to X flip c→0. This reproduces complementary channel exactly for all inputs with arbitrary reference, because prior refined branch same and coin probabilities equal. Enhanced channel degradable. No assertion original overlapping-erasure channel degradable.

The refined channel's first-matching product Weyl input covariance is exact: right multiplication of first independent Haar gates relabels controls preserving reference measure; π posterior σ_y unchanged, hence all chosen sets and selected rank-one POVM unchanged, and joint j transformed branch is actual input-rotated one. Coherent information concave for degradable channel via data processing and maximized at π by product pair Weyl twirl. For arbitrary CPTP encoder, purify its discarded environment E; logical coherent info differs from physical input Ic by subtracting S(E|comp). Degradation and weak monotonicity imply S(E|comp)≥0, as earlier disjoint-pair converse. Thus logical rate bounded by physical π maximum.

At π, branch purity after y,j gives coin-averaged conditional Ic=[S(CY)−S(X)+S(CX)−S(Y)]/2 = [S(C|X)+S(C|Y)]/2. Hence for reliable code sequence with logK=O(L) (Schmidt-number or physical-dimension bound) and continuity of reference conditional entropy,
log₂K ≤ E_π G_m(σ_y)+o(L).
Near-optimizer slack negligible. Continuous y handled as conditional cq entropies, not differential entropy. Scope requires efficient original fine branch with no additional unobserved quantum environment (ordinary Haar full records); arbitrary encoder environment handled above.

## 3. Recent-window Jensen and hybrid upper at every diverging horizon

At time T≥w, condition solely on last fixed w full layer labels, averaging every earlier label. Unitality of average earlier instrument leaves π exactly, fresh gates/masks independent, and unnormalized branch linear, so conditional mean of full physical posterior equals actual mixed-input w-window normalized posterior, with harmless matching parity translation. By concavity of G_m,
E G_m(σ_{L,T})≤E G_m(σ_{L,w}).
At fixed w, actual physical posterior factors over persistent-cut renewal segments as audited. Any hybrid segment choice from teleportation_hybrid_scattered_converse.md is a valid global A,X,Y triple: union all special erased A_j as common A, union ordinary disjoint sets as X,Y. Measure each special A_j with a rank-one POVM realizing or approximating E_F of residual R_j,B_j (HJW pure-decomposition theorem: A_j purifies R_jB_j). Product POVM on common A is rank-one; if desired shorten to ≤dim(A)² without increasing objective. Conditional residual state factors across segments. Ordinary segment coin average Ic equals Sσ_j−w_j; each special segment lies entirely in common retained C after its A_j removed, so conditional entropy contribution equals entropy of residual physical state, average E_F. Therefore G_m(σ)≤Sσ−Opt_hybrid(y,m) pointwise. Previous fixed-depth scalar renewal LLN gives
C_scatter(δ)≤inf_{w fixed≥0} [h_w−H_w(2δ)]
for every deterministic horizon sequence T_L→∞ (in particular T=oL, but upper does not require sublinear times). H_w is hybrid resource of earlier note; w=0 no time gives appropriate π product bound (or omit w=0). This is always at least as strong as preceding inf_w [h_w−W_w(2δ)] recent-window disjoint-pair upper. Strict fixed-depth comparison remains proven at some δ for each sufficiently large fixed w; strict comparison after inf over w not automatically guaranteed. No matching lower.

## 4. Cooperative finite-window hierarchy (optional strictness not claimed)

At fixed w let X_1,...,X_n iid geometric renewal segments with sizes s_i and normalized posteriors σ_i, mean size Es. Define
U_{w,n}(δ)= (1/(n Es)) E G_{floor(δ Σ_i s_i)}(⊗_{i=1}^n σ_i).
This allows common-erased rank-one measurements jointly across different segments, unlike local E_F hybrid mode. For actual cyclic renewal record, anchor first cut after fixed origin and group completed segments into consecutive blocks of n (fixed). Use minimizing triple/POVM in every complete group and no erasures in residual wrap/≤n−1 segments. Combined two-bin budget≤floorδL (floors sum≤floor total), product choices, conditional entropy additive across groups. Unused sites contribute ≤log₂d each, count O(logL) w.h.p. at fixed n,w. Renewal reward LLN therefore gives limsup E G_m(σ_{L,w})/L≤U_{w,n}(δ). All segment state distributions exact after ignoring irrelevant crossing controls, objective depends only normalized segment states. Thus for T_L→∞,
C_scatter(δ)≤inf_{w fixed,n≥1} U_{w,n}(δ),
in addition to hybrid bound (take minimum if hierarchy with fixed per-group budget misses stochastic cross-group allocation). One can optimize randomized budget conditional on group, using strict slack and LLN as hybrid proof, further improve upper.

The expected numerator a_n is subadditive in n: for products of two groups, choose separate minimizers, budgets floorδ total≥sum floors, product POVM, add conditional entropies. Thus lim_n U_{w,n}=inf_n U_{w,n}. A Kingman version applies to stationary iid segment sequence, but expectation subadditivity alone suffices. This is a controlled upper hierarchy, not an assertion that cyclic finite-ring G_m exactly equals its limit (collective measurement correlations and locking prevent naive small-wrap lower bound). Nor is a strict collective improvement over local hybrid proven.

Prior standard machinery: rank-one environment refinement, HJW pure ensemble realization, degradable channel Ic concavity, weak monotonicity. Specific adaptive overlapping-pair concave functional and recent-window hierarchy are the application. Independent mathematical audit passed; external priority review remains pending. No exponential passive consequence.


## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

