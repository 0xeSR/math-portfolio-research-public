**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections 1–2 independently mathematically audited PASS. Exact conditional likelihood omission and simultaneous thick winding-region pressure control at exponential horizons. Classical actual-record denominator theorem only; no quantum numerator, entropy plateau, complete Lean formalization or passive lifetime assertion.

# Quenched omission control on all winding-connected record contours

Exact auxiliary bound from actual Born law CP omission, not a quantum contour representation or mean plateau proof.

On L×T brickwork vertex graph (bounded degree Δ≤4), ordinary full fine record density q_V relative product reference ν (true Haar/mask priors, uniform outcomes). For any deterministic vertex set S, B=V\S, conditional density r_{S|B}=q_V/q_B on q_B>0. Actual q_B disintegration gives
Pr_actual(r_{S|B}<e^{-u}|B) ≤ e^{-u},
and CP omission gives r_{S|B}≤e^{C|S|}, C=4 ln d, uniformly incoming state. Thus for any fixed connected S of m vertices, lower likelihood failure at e^{-λ m} ≤e^{-λ m}, even conditional entire complement record.

Count connected sets of size m by rooted spanning-tree traversal of length 2(m−1): ≤|V| Δ^{2(m−1)} (multiple traversal representations harmless). For any chosen family requiring m≥c0 L (e.g. winding-support connected contours spanning spatial circumference; use conservative c0 fixed by geometry), union over all connected sets and m≥c0 L yields
Pr(∃such S with log r_{S|V\S}<−λ |S|)
 ≤ |V| exp[−(λ−2 ln Δ)c0 L]/[1−e^{−(λ−2 ln Δ)}]
for λ>2 ln Δ. Since |V|=O(LT), this is exp-small for T≤e^{αL} and α<c0(λ−2 ln Δ). Applies also adaptive selection of such contour using entire record, by set union. Upper likelihood cost deterministic C|S|. Thus at exponential horizons the conditional likelihood correction can be bounded *along every winding connected support* by constants per contour vertex, not by full spacetime volume. No assumption h∞>0, no global record normalization concentration needed.

For arbitrary nonnegative test f on full labels, exact change of measure supported on q_V>0:
E_actual [f/r_{S|B}]=∫ q_B f 1_{q_V>0} dν_B dν_S.
This allows replacing actual conditional contour record by independent reference labels at a cost localized on S. In particular E_actual f 1_{r≤e^{C|S|}}≤e^{C|S|} E_{q_Bν_S} f (no support issue for upper). Conditional complement q_B may encode arbitrary boundary entanglement, not assumed product.

Potential Peierls route: if a rigorous nonnegative contour expansion of Born-normalized entropy loss or a high-spectrum hitting event yields contour terms whose independent-reference fractional norms beat these per-vertex costs (after appropriate coarse graining), then one could union over winding supports without paying annealed global pressure gap ψ(2)−r across LT. Existing low-p contour establishes a concrete special case through record-baseline covariance; extending to all positive h∞ would require actual typical boundary states and quantum contour weights controlled by positive entropy density. This note supplies only the exact quenched denominator control, not that missing numerator or expansion. Conditional record finite-dependence alone is insufficient because conditioning can create long-range synergy.


## 2. Uniform quenched pressure for thick winding-connected regions (stronger record theorem)

For every ε>0 and finite α>0 there is fixed sufficiently large even integer k=k(ε,α,d,p), such that at ring L→∞, horizon T≤exp(αL) (and T≥k), partition brickwork vertex graph into geometric coarse boxes of side lengths between k and 2k, with complete boxes (merge remainders of width/height <k into last neighboring tile). Let S be any connected union of n coarse boxes with n≥c0 L/k for a fixed c0>0 (in particular noncontractible spatial-winding supports, with a conservative c0 from L=2W and maximal box width 2k). Then with probability 1−exp(−Ω(L)) under the actual full Born record law, SIMULTANEOUSLY for every such S,
| log(q_V/q_{V\S}) − r(d,p)|S| |≤ε |S|.
Here r(d,p) is classical record pressure per brickwork vertex from the audited finite-dependence/pressure theorem, natural logarithms; notation q_{V\S} means true marginal density, embedded on full record. This is conditional likelihood given *all outside labels*, even future and spatial surroundings, not independent reference approximation. Conditional supports only on positive actual full density. No p-phase assumption. Proof follows; independent mathematical audit passed.

### 2a. Shape-uniform concentration of marginal log density

For every ε0>0 there exist c>0 and L0 such that every deterministic finite vertex subset U on ring width W≥L0, any time extent, under its actual marginal law,
Pr(|log q_U−D_U|>ε0 |U|)≤3 exp(−c |U|).
Empty U trivial; constants d,p,ε0, not shape. To prove, choose fixed fine packing box side k0 and gaps ≥2 columns and ≥2 rows so no shared-wire adjacency across retained boxes. Cover space periodically by retained width k0 intervals separated by gaps, leaving possible leftover O(k0) columns at wrap, and time similarly using offsets. Average uniform cyclic spatial start and time offset: each vertex retained with probability ≥1−O(1/k0)−O(k0/W). For W sufficiently large, choose deterministically an offset retaining B⊂U with omitted |U\B|≤η |U| where η>0 arbitrarily small by choosing k0 large. B decomposes into B_i intersections with fine boxes; they may internally disconnected but distinct boxes share no wire. Hence q_B=∏ q_{B_i} and their log densities independent under actual q_B. Each nonempty piece has ≤k0² vertices, log density bounded above C k0² and negative tail ≤e^(−u) by CP omission of all its labels. Its mean D_{B_i} in [0,C k0²]. Thus each centered variable X_i has uniform bound on E[X_i² exp(|X_i|/2)] finite (constant k0,d), using upper bound and negative tail. Taylor mgf inequality gives E exp(λ X_i)≤exp(C0 λ²) for |λ|≤1/2. Number nonempty pieces≤|U|; Chernoff bounds deviation of Σ X_i by ε0 |U|/4 with probability≤2 exp(−c1|U|), choosing fixed λ small. Actual full law marginal on B is q_B.

Deterministic omission upper log q_U−log q_B≤Cη |U| and stochastic lower ≥−ε0|U|/4 except exp(−ε0|U|/4). Mean difference D_U−D_B∈[0,Cη |U|]. Choose Cη≤ε0/8. Combine to get displayed 3-tail bound after weakening exponent. For bounded W excluded choose W≥L0 as stated; all asymptotic ring uses meet this. Fine boxes need not match coarse box boundaries or parity; uniform finite-size bound on piece log densities valid arbitrary shape.

### 2b. Mean pressure for union of coarse boxes

Choose coarse boxes with width/height between k and 2k, k large (W≥2k, T≥k; if W/T leftover merge last tile, all lengths bounded as above; parity adjustment not essential since pressure theorem holds both). Degree of coarse shared-adjacency graph bounded by absolute Δ_c (e.g. nearest/diagonal box neighbors; use generous constant if staggered pairs). For any union S of n complete boxes, omit a fixed-width boundary strip inside each box to leave disjoint rectangular interiors with no shared wire adjacency. Removed count O(k n), every interior rectangular pressure error ≤C(width+2height)=O(k) by audited open rectangle surface bound. Their record marginals independent, D sum. Omission adds mean between 0 and C·O(k n). Thus uniformly
|D_S−r |S||≤C1 k n,
while k² n≤|S|≤4k² n. Therefore marginal log q_S differs from r|S| by at most ε |S|/3 except exp(−c_ε|S|), once k sufficiently large, by 2a and mean error C1/k. This holds regardless S shape/connectedness and whether union touches initial/final time; product π initial law and exact omission already ensure pressure comparison for rectangles.

### 2c. Conditioning outside costs only inner boundary

Let B=V\S, D={v∈S with a shared-wire neighbor in B}, S°=S\D. Since S° and B share no wire, exact marginal independence q_{B∪S°}=q_B q_{S°}. Every vertex in D lies within fixed graph-distance1 of some coarse tile boundary, hence |D|≤C2 k n. Conditional densities r1=q_V/(q_B q_{S°}) and r2=q_S/q_{S°} are actual likelihoods of D conditioned on B,S° or S° respectively. Both satisfy deterministic upper log r_i≤C|D| and actual negative-tail bound Pr(log r_i<−u)≤e^(−u); latter for r2 under full law uses its true marginal. Positive actual full density ensures relevant marginal densities positive a.e. Therefore
log(q_V/q_B)−log q_S=log r1−log r2,
and absolute difference≤C C2 k n+u except probability≤2e^(−u). Choose u=ε|S|/3 or smaller, k large enough boundary fraction C C2/k≤ε/3 with adjusted thirds. Combining 2b, for every fixed S probability of failure of target conditional pressure tolerance ≤5 exp(−c'_ε |S|). No independence between numerator/denominator events or contours needed.

### 2d. Union at exponential horizon

Number connected union supports of n coarse boxes ≤N_c Δ_c^{2(n−1)} by rooted tree traversal (N_c=O(LT), crude enough), including periodic spatial topology, boundary row boxes. Union over n≥c0 L/k has failure ≤
5 N_c Σ_{n≥c0 L/k} exp[−(c'_ε k²−2 ln Δ_c)n].
Fine packing constant c'_ε depends d,p,ε, not coarse k. Pick k large so c'_ε k²−2lnΔ_c≥c'_ε k²/2 and c0 c'_ε k/2>α+1 (increase further for prior geometric bounds). Since log N_c≤αL+O(logL), geometric series gives exp(−Ω(L)). Winding connected union must have at least W/(2k)=L/(4k) boxes if spanning noncontractible circumference; choose c0≤1/4 or restrict family by count. This proves simultaneous conditional pressure normalization for all such supports even adversarially selected from full record. For a fixed α one may choose k sufficiently thick; no claim k uniform over α→∞.

### Scope/possible use

This improves per-vertex CP omission bound in §1: on every thick winding-connected support actual conditional denominator has logarithm r(d,p) times its volume up to arbitrarily small relative error, despite conditioning all future/outside labels. Boundary correction is O(perimeter across tiles). Therefore a hypothetical quantum contour/fractional-moment bound for numerator contributions supported on thick S could be normalized by actual pressure r locally without paying global spacetime likelihood gap or worst-case C|S|. One can choose fractional tilt a near1 using established classical pressure derivative ψ'(1)=r to reduce bulk penalty (still must balance coarse cell volume and quantum surface tension). The missing step remains a valid geometric quantum contour expansion and a proof of sufficient local numerator decay from h∞>0. No entropy plateau, positive-phase lower, or Markov property conditional on outside is inferred from this classical theorem.


## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

