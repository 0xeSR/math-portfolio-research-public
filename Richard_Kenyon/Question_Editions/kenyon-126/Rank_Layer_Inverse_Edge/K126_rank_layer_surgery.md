# K126: exact rank-layer surgery and speed-n bound for microscopic inverse-edge events

This elementary microscopic mechanism applies to any product Bernoulli strict-chain field on an X×Y rectangle with success probabilities bounded in [p_min,p_max]⊂(0,1), in particular the periodic reference fields of K126. It neither assumes nor proves full strictly bulk-active convergence. It gives a quantitative reason that an equality plateau must be analyzed at the same exponential speed as the axis costs, not only by the speed-n² variational law.

For each successful vertex v, let r(v) be the longest strict chain ending at v. Let D(q) be the longest strict chain in the southwest prefix through q. At fixed integer rank k≥1 delete the entire set A_k of successes with r=k. Call the resulting field T_k(ω).

**Exact identity.** For every prefix q simultaneously,

    D_{T_k(ω)}(q)=D_ω(q)-1_{D_ω(q)≥k}.

Indeed along any strict chain its ranks strictly increase and are at most D_ω(q) within the prefix. If a chain has maximum length m=D_ω(q), its ranks must be exactly 1,…,m. When m≥k every maximum chain loses exactly one site after deletion and no length-m chain remains; when m<k no maximal chain loses a site. This proves the formula. More generally removing all ranks in any fixed finite set S simultaneously gives

    D_{T_S(ω)}(q)=D_ω(q)-|S∩[1,D_ω(q)]|.

The lower bound follows by deleting the chosen levels from a maximal chain; the upper bound follows because a chain remaining after deletion has strictly increasing ranks among [1,D_ω(q)] excluding S.

**Surgery size and multiplicity.** All successes of one rank form an antichain for the strict product order (both coordinates increasing). Any such antichain is a subset of a path of west and north steps from (X,1) to (1,Y). To see this, sort its points by increasing y, resolving equal y by decreasing x. Across successive distinct y values all x values are nonincreasing by incomparability. Interpolate the ordered points with west/north paths and append the two endpoint segments. Thus at most X+Y−1 vertices can be deleted and the number of possible one-rank supports is at most

    binom(X+Y−2,X−1) 2^(X+Y−1) ≤ 2^(2(X+Y)).

For a fixed image ω' under T_k, every preimage is ω' with an antichain of zero sites restored to one, so this count also bounds all preimage multiplicities. For T_S the number of possible unions of |S| such antichains is bounded by the corresponding |S|-th power, even without knowing their original ranks.

**Conditional weighted inequality.** Let P be the underlying product law, B={D(X,Y)≤M}, E any event contained in B, and T_k(E) its image. Deleting successes preserves B. Every original atom has weight relative to its image bounded by

    P(ω)/P(T_kω) = ∏_{v∈A_k} p_v/(1−p_v) ≤ exp(C_1(X+Y)),

where C_1=max(0,log(p_max/(1−p_max))). Summation using the above multiplicity yields

    P(T_k(E)|B) ≥ exp(−C(X+Y)) P(E|B),

with C=C_1+2log2. The same estimate with factor |S| in the exponent holds for T_S, uniformly over the deterministic selected ranks. All probabilities are exact finite product probabilities; no stochastic association under B is needed.

## Application to inverse plateaux

At an axis source Z, let q_h=(X−Z−h,Y−h), threshold for feasibility D(q_h)≤M−h. Take an integer interval h∈[h_1,h_2] with h_2≤M and suppose an event E⊂B guarantees

    D(q_h)≤M−h+ell

throughout that interval. If S={1,…,ell}, surgery gives D'=max(D−ell,0), so all those h become feasible in T_S(E). Its conditioned probability is at least exp(−C ell(X+Y))P(E|B). With ell=1 a discrepancy of one above threshold can therefore be removed everywhere along a macroscopic interval by at most O(n) bit deletions, at conditional probability penalty no worse than exp(−O(n)). The normalized chain and clipped profiles change by at most ell/n uniformly, so this surgery also preserves the same limiting variational minimizer whenever the original fields converged to it. No extra shape estimates can distinguish them at speed n².

For a field whose axis threshold was blocked by rank-one overage throughout a macroscopic plateau, deleting rank one forces at least the right-hand end of that plateau to become legal while preserving the macroscopic profile. This is an exact conditional-probability bound for the actual reference model, not just the deterministic synthetic-field example. Conversely the bound need not be sharp, does not prove nonvanishing probability, and gives no exact distribution of the overage (which could grow sublinearly). The boundary-axis optimizer also incurs speed-n costs, so the surgery inequality alone is insufficient to identify the coupled optimizer.

Primary-source context: Kenyon–Prause, The genus-zero five-vertex model, arXiv:2101.04195, §5 Q1. The periodic factorization, reference-cap reduction and inverse exit test are those already derived in K126. This is a simple poset-rank identity plus a weighted counting argument. No novelty priority or unrelated principal Lean claim; K126 remains partial.
