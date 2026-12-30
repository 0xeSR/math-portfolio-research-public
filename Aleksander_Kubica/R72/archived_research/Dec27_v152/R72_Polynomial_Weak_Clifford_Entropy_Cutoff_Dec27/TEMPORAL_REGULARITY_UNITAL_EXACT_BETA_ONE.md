# Temporal-regularity smoothing: exact entropy coefficient for unital noise at every fixed β>1

December 28. This removes the coarse β/[2(β−1)] upper constant of CLIFFORD_SUBPOLYNOMIAL_BOUNDARY_AND_BETA_ONE_TWO and PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE in the Pauli/unital class. Rare temporal clusters of MANY symmetric-difference faults caused the previous n²p ratio loss; they require many same-history close pairs, atypical in each individual physical history. Discard these histories before collision second moment. No physical conditioning on gate draws or arbitrary input states; Pauli path distribution independent input.

## Theorem

Fixed d, connected constant-edge-coverage FULL perfect matching independent exact two-design circuits, homogeneous independent generalized Weyl unitary noise per site/layer with total nonidentity probability p=n^-β for any fixed β>1 (can also include constants/subleading factors provided a=ln1/p~β ln n). Then if t p a→c∈(0,∞), c≠2ln d, minimum arbitrary-replacer half diamond, actual-restart and τ-replacer all converge1 below2ln d,0 above. Exact leading t*=2ln d/S(J_N). For qubits arbitrary homogeneous unital CPTP via canonical Pauli rotations. Actual Haar and arbitrary exact designs, not merely Clifford; distinguish one fault prefix proof upgrades. For d>2 only Weyl-unitary mixture stated, not every unital CPTP. Genuinely nonunital extension requires separate centered regularity cancellation; not in this note.

## 1. Individual history time regularity at negligible cost

At fixed count k∈[c_- n/a,c_+n/a], k=Θ(n/ln n), fault set uniform k-subset of M=nt site-time locations. Marks independent homogeneous nonidentity Weyls (Pauli qubit). Choose L0=ceil(A ln n) with fixed sufficiently large A specified by moment gap below; define an event crowded if another event of SAME history lies within 2L0 in time (sites arbitrary, same row allowed). Number crowded B(E). For each event conditional location, at most n(4L0+1) nearby other positions, hence union bound
    E B(E) <= k(k−1)n(4L0+1)/(M−1)=O(k² L0/t)=O(k np L0)
uniform typical k. Since β>1, np=n^{1−β+o(1)}, let δ=(ln n)^−1/2. Then np L0/δ→0, and Markov
    Pr[B(E)>δ k]=o(1)
uniform typical k. Call regular event G(E) iff B(E)<=δ k. We condition suffix on typical count AND regularity; both are independent physical fault choices, probability1−o(1), normalized resulting channel CPTP (mixture unitary paths). Dropping atypical/nonregular channel costs exactly <=their total probability half diamond, all probes.

## 2. Conditional spatial law and overlap accounting

For two independent uniform k-histories E,F before regular conditioning, overlap s=|E∩F|, r=k−s. Binary Z differences occupy 2r positions. Arbitrary Weyl marks: distinct one-sided positions nonzero difference, overlap may additionally contribute nonzero difference mark if marks differ (including inverse/order convention, product identity iff same labels). Thus m=2r+s' distinct nonzero difference events, 0<=s'<=s, m<=2k. Conditional s,s' the unconditioned difference location set uniform m-subset of M by full location-permutation symmetry of histories/marks. Conditional on both histories regular this global symmetry may break, so do NOT assert uniform difference set globally after conditioning.

However regularity depends only on each history's multiset of TIMES, not sites or marks. Further condition on row-by-row category counts/multisets (E-only,F-only, overlap with each relevant mark pair, and empty) of original two histories. Product of arbitrary site permutations within each row acts transitively on assignments with those fixed multisets, preserves both uniform history laws and regularity. Thus conditional spatial assignments uniform and factor independently across rows (Cartesian product support), as in CENTERED_ROW_ASSIGNMENT_AUDIT. In particular each row's difference-mark operator average T_j for j nonzero difference events is stochastic translation, support uniform j-site subsets and nonzero marks assigned accordingly. On label uniform complement u⊥ and v=normalized(δ0−uniform), <v,T_jv>=−1/(q−1), ||T_jv||,||T_j†v||<=sqrt(2/n) for j<=2k<n. No self-adjoint requirement for d>2. Gate heatbath P_g as prior, independent of all histories/regularity.

For fixed time/category/mark profile, averaged collision of two relative unitary paths has EXACT baseline1/q and deviation given by v→v product, as in SPECTRAL_CLUSTER_BETA_TWO and Haar relative covariance. Conditional regular-pair average:
    E_reg collision = 1/q + E_uncond[1_{G(E),G(F)} deviation]/Pr[G]^2.
The baseline remains exactly1/q; do not multiply its upper bound by 1/Pr[G]^2. For absolute deviation terms, we may bound unconditioned weighted sum over profiles by summing all difference time profiles compatible with SOME regular original pair, using unconditioned uniform difference-set weights given overlap s,s' (regular/mark subevents can only decrease probability, and bound uniform mark/type summaries). Divide by Pr[G]^2=1+o(1) for these deviations only. This preserves proper binomial denominator without assuming temporal regularity independent of overlap.

## 3. Short-chunk excess bounded by crowded events

Given a difference event profile compatible with regular E,F, color each nonzero difference event by one of E or F that contains it (one-sided forced; discordant overlap choose either). Each event distinct position, sorted nondecreasing time (ties arbitrary). Total number of events that are crowded in their assigned original history <=B(E)+B(F)<=2δ k; call this bound B_crowd. For any consecutive chunk of ℓ≥3 difference events with consecutive time gaps<=L0 (including same-row gap0), each of its ℓ−2 sliding triples contains two events of same color by pigeonhole. Their time separation <=2L0, so both are crowded in their original history. Every event belongs to at most3 triples, whence
    ℓ−2 <=3 * (#crowded events in chunk).
For ℓ=1,2 bound ℓ<=2+3 crowded trivial. Thus for any partition into short-gap chunks, sum lengths m<=2*(#chunks)+3 B_crowd. This is deterministic and requires no probabilistic independence of coloring.

## 4. Spectral-cluster enumeration with weighted long gaps

Use prior constant moment contraction on u⊥ for any g-layer stretch:
    P_g=Q_v+E_g, Q_v=|v><v|, ||E_g||<=κ^floor(g/b)
with fixed κ<1, coverage b. Sum H=Σ_{g>=1}||E_g||<=constant. Choose A in L0=ceil(A ln n) large enough that sum tail
    H_long=Σ_{g>L0}||E_g|| <= n^-4
for all large n (any power>3 suffices). For each time-node profile (j_1,...,j_l positive multiplicities sum m), expand each positive gap as Q or E. Further classify each internal E gap long (>L0) or short; sum its weighted lengths at cost H_long or H respectively. Number compositions/splits/classifications <=C^m (fixed C). Each spectral cluster with ≥2 time nodes contributes norm at most (2/n) times product E norms; singleton time node contributes 1/(q−1) in absolute. Count increasing cluster start times t^c/c!, relax timing constraints among chunks, site sets per time binom(n,j_i)<=n^j_i. Divide by binom(M,m)>=M^m/(2m!) (m=O(n/lnn), t≫n), as previous.

For no-singleton spectral cluster terms, let h=floor(m/2), c<=h clusters, d=h−c deficit. Total long INTERNAL E gaps L_count. Splitting each spectral cluster at its long gaps (and including same-row event repetitions within short chunks) yields c+L_count short chunks. Deterministic Section3 gives
    m<=2(c+L_count)+3 B_crowd,
hence d<=L_count+ceil(1.5 B_crowd)<=L_count+3δ k+1.
Base weighted count c=h:
    (m!/h!) t^(-(m−h)) (2/n)^h <=(C m/M)^h (m/t)^(m−2h).
Reducing c by d costs ratio <=[C m n/t]^d <=[C(2+R)]^d, where R=n²p=n^{2−β+o(1)} (if R<1 bound by constant). Long E sums multiply n^-4 each. Thus for compatible profiles
    [C(2+R)]^d n^-4L_count
       <= [C(2+R)]^(3δk+1) [C(2+R)n^-4]^L_count.
Since β>1, R<=n eventually, latter factor ≤1 (indeed decays). Sum over possible c,L_count at most poly(m), absorb into C^m. Overall no-singleton absolute deviation <=
    C^m (C m/M)^h (m/t)^(m−2h) exp[O(δ k ln(2+R)+ln(2+R))]
    <= C^(2k) (C k/M)^r exp(o(n)),
because h>=r, k/M=Θ(p), m/t=O(np)→0, δ k ln(2+R)=O(δ n)=o(n). This recovers exact entropy exponent; arbitrary clustering within one short time window no longer leads large R^k loss.

Exactly-one singleton spectral cluster term unchanged (drop regularity in absolute count): c<=ceil(m/2), m−c>=h; q-scaled contribution <=C^m(m/t)^h <=C^(2k)(C k/t)^r. At least two singleton clusters q-scaled <=C^(2k)/q. These are previous bounds, valid np→0 and k=o(n).

## 5. Average overlaps and derive exact entropy

Unconditioned overlap s=k−r probability <=binom(k,s)(2k/M)^s. Identical location sets r=0 trivial collision≤1 paid (2k/M)^k (even marks differ). For r>=1 combine absolute deviations above, overlap weights and binomial sum as before. Regular-pair denominator Pr[G]^2=1+o(1) on deviations, baseline1/q exact. Thus
    q E Tr J_(k,reg)^2 −1
       <=(1+o(1))[C^(2k)/q + (C np)^k + q(C p)^k exp(o(n))]
with exp(o(n)) uniform typical k; Choi purity equals expected relative unitary collision for Haar/exact designs by prior covariance identity. For c>2ln d choose c_->2ln d below c. Third exponent 2n ln d−k a+o(n)≤−Ωn. First exp−Ωn. Second exponent −k(β−1+o(1))ln n+O(k)≤−Ωn because β>1 fixed. Hence normalized suffix conditional typical/regular CPTP channel Λ_good Choi trace error exp−Ωn by Cauchy-Schwarz and convex mixing. Actual suffix differs by o(1) half diamond (discard probability). This is not merely Choi error on actual unsmoothed channel.

For complete upper, use UNITAL_DISTINGUISHED_FAULT_FULL_RANGE proof: prefix T=o(t), T/n→∞, npT→∞ exists because β>1,a=o(n). Condition all but one of arbitrarily many actual unitary Weyl faults, absorb fixed background into modified exact-design gates, distinguished location uniform entire T (excluded fraction expected O(p)), large θ∼n with T/L→∞ smooths Uhlmann witness of Λ_good vs τ. Full diamond upper all reference, actual restart τ. For Clifford equivalently direct TV of Pauli label mixture on entire suffix, but actual Haar follows prefix. Lower arbitrary comparator heavy support rank as before (proper binomial entropy including (d²−1)^k marks), c<2ln d.

This yields exact leading entropy cutoff at every fixed β>1 for unital qubit/Weyl mixture noise, extending previous coarse β/(2(β−1)) constant. The temporal regularity smoothing cannot automatically be imposed on arbitrary CPTP normalized count maps in diamond (physical probability input-dependent); centered first-exit cancellation also needs multivariate boundary analysis. Nonunital separate proof pending. Historical priority unconfirmed. AI-assisted research.
