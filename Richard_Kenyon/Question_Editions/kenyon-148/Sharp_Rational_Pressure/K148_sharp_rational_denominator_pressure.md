# K148 — sharp rational-denominator order of the zero-field endpoint pressure

**New partial theorem (internally independently reviewed):** for fixed positive finite product periods A_i B_j<1, define the effective velocities
    v_0=av(1/B)/av A,   v_1=av B/av(1/A).
At either rational endpoint i, write v_i=p/q in lowest terms (q≥1). The order of the endpoint-near sqrt(N)-scale log partition function is q^(−3/2), with upper and lower constants bounded uniformly on compact parameter sets of fixed periods. In particular this gives a quantitative sufficient comparison between arbitrary two rational endpoints when their denominators have sufficiently disparate sizes, not just qualitative neighborhoods of irrational parameters. It does NOT give the exact coefficient for each array, the full rational competition, or the irrational subsequential cluster sets.

Inputs: the previously reviewed generalized stochastic gauge, uniform periodic walk local CLT and tube estimate in ../Two_Period_Zero_Field_Selection/K148_two_period_rational_lower.md, and the generalized contour reference, radial loss bounds and cancellation decomposition in ../Two_Period_Zero_Field_Selection/K148_two_period_upper.md. All constants below may depend on a fixed compact set of allowed positive product arrays and its fixed period dimensions, but not on the rational denominator q. Statements of endpoint limsup/liminf take N→∞ at each fixed array (and hence fixed q); no uniform threshold in q is asserted.

## 1. Lower bound by concatenating each rational lane cycle

The prior stochastic gauge makes W_m exactly the trace of the actual stochastic row product, and in separated lanes each particle near endpoint 0, or each hole near endpoint 1, follows independent periodic first-success or Bernoulli walks respectively. Their velocity v=p/q and the earlier periodic local CLT with conditioned tube estimate give a uniform endpoint probability at least c/sqrt(T) for a length-T period-compatible walk with target displacement within 2sqrt(T) of Tv, while staying in a Ksqrt(T) tube about its mean line. This holds uniformly in initial spatial/temporal residues and arbitrary sufficiently large period-compatible T.

Set J=floor(sqrt(N)/(D q^(3/2))), M=qJ, with large fixed D specified below, and use M particles at endpoint 0 or M holes at endpoint 1. For fixed q and large N, M/N→0. The lane centers are
    C_l(t)=l N/M+t v modulo N,   l=0,...,M−1.
Their separation is N/M≥D sqrt(qN). After N rows the center permutation is l↦l+pJ modulo M, consisting of J disjoint cycles of length q by coprimality. Designate one lane in each cycle.

**Key modification of the previous rational-lane proof:** concatenate the q independent length-N walk segments in a cycle into one length-qN walk, rather than independently prescribing a start offset at every lane and paying q separate endpoint penalties. Choose its starting integer x_0 within an interval of width Lsqrt(qN) about the designated lane center. Require this concatenated walk to end exactly at x_0+pN and stay within Ksqrt(qN) of its mean line throughout. This target displacement equals qNv exactly. Because N is period-compatible, concatenating the physical walk rules across the q segment times uses the same deterministic periodic environments as simultaneously evolving the q lanes over N rows; reducing lifted spatial positions modulo N preserves all transition probabilities. The endpoint/tube event has probability at least c/sqrt(qN), uniformly in the starting position. Its intermediate positions at times N,2N,...,(q−1)N are precisely the initial positions in the q−1 successor lanes. Thus summing over the at least Lsqrt(qN)/2 available integer starting positions contributes at least Lc/2 per cycle. Choose fixed L large enough for Lc/2≥2.

Throughout simultaneous time t∈[0,N] each lane's particle or hole position lies within (L+K)sqrt(qN) of its moving center. Any single walk displacement is at most v+2Ksqrt(qN) by the tube bound. Choose D>10(L+K+max|v|+2), where the maximum is over the compact parameter set: the lanes remain separated sufficiently to avoid any truncation in each particle scan and to keep holes isolated. Consequently the independent walk probabilities coincide exactly with the actual stochastic row evolution, by disjoint gap scans as in the earlier lower theorem. Each cycle's joint path maps to a legitimate return of the unordered torus state after N rows. There is no overcounting: the actual row histories distinguish one position in each disjoint moving lane strip at each time, from which all q successive segments and the designated starting position of a cycle can be recovered uniquely. Choices between different lane cycles concern disjoint strips and independent walks, so their factors multiply.

Therefore the endpoint-near sector (m=M or N−M) satisfies
    W_m ≥ (Lc/2)^J ≥ 2^J,
and
    liminf_(N→∞) (log W_m)/sqrt(N) ≥ (log 2)/(D q^(3/2)).
This improves the older positive constant depending potentially very rapidly on q to the correct arithmetic power q^(−3/2).

## 2. Upper bound by exact rational-orbit block products

In the contour decomposition of ../Two_Period_Zero_Field_Selection/K148_two_period_upper.md let h be the density of the dilute endpoint species. The reference product contributes at most exp(o(sqrt(N))) (macroscopic reference exponent nonpositive); the root prefactor and fixed polynomial factors contribute only exp(o(sqrt(N))). The remaining absolute coefficient bound comes from products of root factors 1+ω a_z on the two classes (ω or ω^(-1), with |ω|=1), with |a_z|=exp(−ND_z)≤1. At most one factor is forced by a prefactor term; this costs at most one bounded block of factors in the upper estimate.

The previous regime A h sqrt(N)→∞ and B h sqrt(N)→0 already give o(sqrt(N)) bounds without irrationality. In the remaining regime h sqrt(N)→d∈(0,∞), consider first the retained phase ranges η h≤y≤M_0 h on each main half arc, with fixed 0<η<1<M_0. (Use a separate symbol M_0, not the lower-bound lane count.) The omitted small-y cells cost at most O(η sqrt(N)) and large-y cells a Gaussian tail times sqrt(N), with constants permitted to depend on d, vanishing after η→0 and M_0→∞. If the excess e/h stays bounded below on a subsequence, the previous additional loss gives ND→∞ uniformly on retained arcs and the result is again o(sqrt(N)). Otherwise e/h→0, and the generalized derivative estimate in that same proof gives consecutive mesh root-factor ratios tending uniformly to exp(±2π i v_i) on each retained half arc. Additional real-pole arc pieces away from the main phase origin do not enter these retained ranges for small h, as already established there.

For rational v_i=p/q, group consecutive retained mesh factors into blocks of q. Within a block, write a for its first factor parameter; the actual remaining parameters converge uniformly to aζ^r, r=0,...,q−1, where ζ is exp(±2πip/q), a primitive qth root of unity. Since |a|≤1 and q is fixed for the N limit, the product uniformly approximates the exact rational-orbit product
    ∏_{r=0}^{q−1}(1+ω a ζ^r)=1−(−ω a)^q.
Therefore the log modulus of each block is bounded above by
    log(1+|a|^q+o(1)) ≤ e^(−qND_first)+o(1).
This is an upper bound even when the ideal product is zero, so no logarithmic lower cutoff is necessary. The o(1) tends to zero uniformly in the block and unit-circle coefficient variable ω (or its inverse) for fixed q and retained ranges. There are O(sqrt(N)) retained factors; the total error is o(sqrt(N)). The incomplete q-block at each boundary and the at most one forced-factor block cost O(q), negligible after scaling; any forced factor itself has modulus at most one, and the previous derivative prefactors have already been accounted for.

The generalized radial lower loss estimates give, for constants c,c'>0 uniform on compact arrays,
    D≥c sqrt(h) y^(3/2) for y≤c' h,
    D≥c y² for y>c' h,
with possible extra nonnegative loss not needed here. In z=sqrt(N)y coordinates, the q-block representative mesh is 2π q/sqrt(N), up to its offset. Since h sqrt(N)→d, the bound on the normalized total of representative factors over one arc is at most a uniform constant times
    (1/q) [ integral_0^{C d} exp(−c q sqrt(d) z^(3/2)) dz
             + integral_0^infty exp(−c q z²) dz ].
This follows by bounding the representative grid Riemann sums with the decreasing majorant on each piece; endpoints add at most O(1)/sqrt(N). The positive constants can absorb subsequence h sqrt(N) within [d/2,2d]. The first integral is bounded by
    C min(d, q^(−2/3)d^(−1/3)) ≤ C q^(−1/2),
where the last inequality follows by splitting at d=q^(−1/2). The second integral is C q^(−1/2) by Gaussian scaling. Thus the total normalized bound is C_* q^(−3/2) after summing the fixed number of main half arcs. Finally take N→∞ for fixed η,M_0, then η→0 and M_0→∞ to remove the omitted-range errors. Uniformity of this resulting constant across any d∈(0,∞) is supplied by the explicit displayed maximization, not by uniform-in-d ratios of mesh factors.

It follows for any sequence m_N/N→i, with fixed rational v_i of denominator q,
    limsup_(N→∞) log^+ W_(m_N) / sqrt(N) ≤ C_* q^(−3/2).
Indeed apply the same sector bounds to a maximizing k, then W_m≤(N+1)max_k Z_{m,k}; arbitrary subsequences of dilute scales have subsubsequences falling in A, B or finite positive d. Straight endpoint m=0,N sectors contribute only O(1) log. All constant factors from root prefactors and reference integral vanish on this scale.

## 3. Quantitative both-rational selection

For an array with both rational velocities of denominators q_0,q_1, suppose
    c_* q_0^(−3/2) > C_* q_1^(−3/2),
where c_*=(log2)/D and C_* are the above compact-dependent constants. Choose a smaller positive gap. The lower theorem gives exp((c_*q_0^(−3/2)−o(1))sqrt(N)) sector weight near endpoint 0. Every sector separated from endpoint 0 has limsup normalized log weight no larger than C_*q_1^(−3/2): otherwise maximizing sectors admit a convergent slope subsubsequence either interior (o(sqrt N)) or endpoint 1 (above bound). Summing at most N+1 such sectors cannot remove the gap. Thus s=m/N→0 in probability. The previous winding concentration and local reduction then give all-west local limit. The reversed inequality with roles interchanged gives all-north.

In particular on any compact allowed regular velocity patch, a fixed rational denominator at one endpoint and a competing rational denominator larger by a sufficiently large constant factor guarantee the corresponding frozen selection. This is a sharp order-of-magnitude arithmetic bound on endpoint sqrt(N) weights, rather than the previous nonquantitative relative neighborhoods. Exact leading constants could still vary with the periodic arrays and both endpoint velocities; no assertion of q alone deciding every competition, nor any full irrational selection, follows.

No principal Lean claim, no full K148 reclassification. Independent review should check the qN concatenation mapping and uniform-over-q constant distinction, the rational block grouping in the previous analytic arc proof, and the integral maximization.

## 4. Exact long resonance windows for irrational velocities (additional consequence)

The lower proof does not actually require exact rationality of v. For any reduced p/q with
    N |qv−p| ≤ 2 sqrt(qN),
the same concatenated qN walk endpoint target x_0+pN lies within the prior uniform LLT+tube range. Define lane velocities to be p/q, not v. At times t∈[0,qN] the deterministic drift discrepancy between the mean line x_0+v t and lane line x_0+(p/q)t is at most N|qv−p| ≤2sqrt(qN), so enlarge the common tube radius from K to K+2. All cyclic lane matching and exact return arguments continue verbatim, because it is the lane velocity p/q that induces the exact integer cycle displacement pN. The constants remain uniform (p/q is bounded by v+O(1) whenever the range condition holds). Consequently for every compatible N sufficiently large with J=floor(sqrt(N)/(D q^(3/2)))≥1, after increasing D by a fixed constant,
    log W_m ≥ (log2) floor(sqrt(N)/(D q^(3/2))),
    m=qJ or N−qJ.
The LLT/tube lower bound is uniform in all sufficiently large period-compatible qN, independent of changing q and p.

In particular if v is irrational and admits reduced approximants p/q with q²|v−p/q|→0, equivalently q|qv−p|→0 along them, there are long windows
    q³ ≪ N ≤ 4 / (q |v−p/q|²)
of compatible N with N/q³→∞; the interval is nonempty with diverging upper/lower ratio because q^4|v−p/q|²→0. Along such windows the corresponding endpoint weight grows at least exp(c sqrt(N/q³)). Continued fraction approximants with unbounded next partial quotient satisfy this approximation condition; no Liouville assumption is needed. This does not establish dominance over the other endpoint or interior sectors, because the latter only have o(sqrt(N)) upper bounds at fixed irrational velocities, which can be much larger than sqrt(N/q³) for q→∞. It does identify a rigorous arithmetic resonance mechanism and its correct dilute-lane scale without perturbing the fixed array parameters.
