# K251 — a critical singular class outside both finite-posterior-atom and common-dominated-block criteria

**Exact existence obstruction to the proposed sufficient-condition dichotomy; NOT a counterexample to the actual exponential forgetting statement.** There is a fixed full-support singular continuous common length law ν with both properties:

1. Every finite one-sided observation posterior of the endpoint hidden length is almost surely nonatomic.
2. For every finite m, the joint observation-vector distribution is Lebesgue-AC, but the conditional distribution of those m observations given their two outside hidden endpoints is Lebesgue-singular for every endpoint pair. Consequently the joint endpoint/observation law has no nonzero component dominated by ν² times any fixed observation measure, so the common-dominated-block criterion cannot apply for any m.

This gives a genuine mathematical example not covered by any of the established sufficient classes, including independent-support component recovery. It does not determine its actual long-distance conditional dependence.

## Critical random interval law

Repeat the independent random binary Cantor construction of K251_singular_no_atoms_block_smoothing.md on countably many compact root intervals forming a dense basis in (1,∞), with positive mixture weights. Change the deterministic contraction to
    R_n=4^(−n) ((n+n0)/n0)^a,  n≥0,
where a>1 is fixed (e.g. a=2) and n0 is sufficiently large that
    r_n=R_n/R_(n−1)=(1/4)((n+n0)/(n−1+n0))^a
lies below a fixed r_max<1/2 for all n≥1. For a parent of length L at depth n−1 use children of length r_n L with independent uniform relative offsets in [0,η] and [1/2+η,1/2+2η], where η=(1/2−r_max)/3>0. All separation, non-atomicity and compact root support statements remain true. The total level-n interval length is O(2^n R_n)=O(2^(−n) n^a)→0, so every realization of the root Cantor and full-support mixture is singular.

## Exact one-sided smoothing persists at the critical logarithmic scale

For any fixed distinct-cylinder assignment, the divergence offset of an unspecified latent coordinate at relative depth d after its fixed prefix of length l has uniform density bounded by
    C R_(l+d−1)^(-1) ≤ C_l 4^d / d^a.
This follows from the fixed parent interval length at that divergence, exactly as in the previous construction. For an m-observation block conditional on the right endpoint, select per observation the shallower-diverging coordinate among its left endpoint and its noise, as before. The triangular elimination and hextree derivatives are identical; the bound is now C ε^m ∏_j 4^(d_j)/d_j^a, where d_j=min of independent geometric divergence depths. Thus P(d_j=d)=3⋅4^(−d), d≥1. The expected reciprocal-scale product is finite because
    E[4^d_j / d_j^a]=3 Σ_(d≥1) d^(−a)<∞.
Independence across rows multiplies these finite bounds. The expected pair small-ball bound C_m ε^m follows, and the same smoothed L² second moment, Fatou, weak compactness, Fubini and countable distinct-cylinder assignment argument gives almost surely a fixed realized law for which every finite observation-vector distribution conditional on its right endpoint is Lebesgue-AC for almost every such endpoint. Averaging the conditional kernel yields a Lebesgue-AC unconditional observation-vector law for every m. The Radon–Nikodym formula relative to ν endpoint prior times Lebesgue then shows every finite one-sided posterior is AC relative to ν and hence nonatomic.

No additional probability theorem or uniformity in m is needed; the probability-one environment events are intersected over countably many finite m and cylinder assignments, just as before.

## But two-outside-endpoint conditioning is necessarily singular for every block length

Fix any realization of the random measure, any outside endpoint cosh values in (1,∞), and m≥1. There are exactly 2m−1 unspecified latent scalar cosh coordinates in the block: m noises and m−1 intermediate hidden lengths. Condition their root labels to any fixed tuple. Each root Cantor support is covered by 2^n intervals of length at most C R_n at level n. Their (2m−1)-fold product is covered by at most 2^((2m−1)n) boxes of side C R_n. For the fixed endpoints and these compact root ranges, the map from the unknown latent coordinates to the m hextree observation values is Lipschitz (the exact cosh map is smooth on compact coordinate ranges inside (1,∞), and so is the arcosh output transformation since observed cosh is strictly >1 there). Thus the output image has covers by that many m-dimensional boxes of side C'R_n; their total Lebesgue volume satisfies
    C'' 2^((2m−1)n) R_n^m
      = C'' 2^(−n) ((n+n0)/n0)^(am) → 0.
This compact image is Lebesgue null. There are countably many fixed root-label tuples, so their union remains null. The conditional observation kernel, supported on this union, is singular for **every** pair of fixed outside endpoints. This is consistent with the one-sided conditional AC proof: holding only one outside endpoint leaves 2m unspecified latent coordinates instead of 2m−1, and the logarithmic slack at the critical exponent allows the former pushforward to be AC.

For the realized law from the first part, the unconditional block observation measure Q_Y is Lebesgue-AC while each two-endpoint conditional observation kernel is Lebesgue-singular, hence also singular to Q_Y. If the joint law Q of endpoints and observations possessed a nonzero submeasure P≤Q with P≪ν²⊗Q_Y, its density would give after disintegration a nonzero Q_Y-dominated conditional submeasure of the respective endpoint-conditioned singular kernels on a positive endpoint set. This is impossible. The equivalence in K251_common_dominated_block_forgetting.md shows that no other fixed finite observation reference η can yield such a nonzero component either.

Finally this law cannot have a positive algebraically independent cosh component of the earlier type: such a component would supply the one-sided observational atom via positive conditional recovery mass, contrary to the just-proved nonatomicity. The same observation rules out the explicit superlacunary component recovery condition.

## Precise scope

This construction falsifies the tempting dichotomy "every full-support singular nonatomic law has a finite endpoint posterior atom or an averaged common-dominated finite observation block". It leaves a genuinely distinct critical regime for the actual hextree problem, requiring a different contraction argument or an actual nonforgetting example. It does not infer nonforgetting merely from failure of sufficient methods. It also gives a sharp geometric explanation for the gap: the number of unknown latent coordinates differs by exactly one under the two conditionings, at scalar dimension 1/2 with a logarithmic correction. No principal Lean claim.
