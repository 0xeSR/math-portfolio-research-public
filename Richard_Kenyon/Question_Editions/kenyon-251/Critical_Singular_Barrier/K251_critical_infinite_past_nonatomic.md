# K251 critical law: every finite-cut posterior remains nonatomic even with unlimited left past

This strengthens K251_critical_singular_outside_criteria.md. The same full-support singular continuous critical random-Cantor law may be chosen so that for every i<j,
    Law(X_i | B_j),   B_j=σ(Y_k:k<j),
is almost surely nonatomic, despite B_j containing the entire infinite left observation history. This still does not prove nonforgetting: the law given all observations could be nonatomic as well. But an actual proof of two-sided finite-atom recovery for this law would now give a genuinely different conditional-law conclusion, and exact two-sided recovery would imply mean TV distance one for every finite cut.

## 1. No atoms in any latent coordinate after finite one-endpoint conditioning

Use the critical contraction ratios, distinct-cylinder assignments, independent divergence-pivot construction and L² bound from the previous note. Fix any finite block of m observations conditional on one outside endpoint; by reversing the row order if necessary, the proof applies to either outside endpoint. Fix a distinct-cylinder assignment for the unknown latent coordinates and the fixed endpoint. For each chosen unknown coordinate v, consider its depth-n binary prefix beyond the assigned base cylinder. Let λ be the pushforward law of the m observation vector from the normalized product of its assigned unknown-coordinate measures, conditional on the realized environment and fixed endpoint. Let λ_β be the subprobability pushforward restricted to a given depth-n prefix β of v. Thus λ=Σ_β λ_β. The previous result says λ has an L² density f almost surely over environment and endpoint sample, so all λ_β have densities f_β≤f and are in L².

Repeat the pair small-ball estimate, restricting the two replicas to use the same depth-n prefix of v; this event is exactly D_v>n for the first-divergence depth of this coordinate. The pivotal offset proof is unchanged because this added condition is on binary paths only, not environment offsets. In particular, with d_k the min of the two available divergence depths per observation row,
    E[ Σ_β ||λ_β * φ_ε||_2² ]
       ≤ C E[ 1_{D_v>n} ∏_(k=1)^m 4^(d_k)/d_k^a ],
where φ_ε is the m-dimensional cube smoothing density, and the outer expectations on the left are over environment and endpoint sample, on the right over the independent path replicas. This follows from the intersection-volume identity for each λ_β smoothing and summing the pair events "both in β", disjoint over β, before applying the same conditional pair bound. The product on the right is integrable: d_k independent and min-depth tails 4^(−d), so a>1. The indicator tends to zero almost surely. Dominated convergence gives a bound tending to zero as n→∞, uniformly in ε.

For fixed n there are finitely many β, and convolution by the approximate identity converges in L² for every f_β∈L². Fatou as ε→0 therefore yields
    E ∫ Σ_β f_β(y)^2 dy ≤ C E[1_{D_v>n} ∏ 4^(d_k)/d_k^a] →0.
For nested digit prefixes the integrand S_n(y)=Σ_β f_β(y)^2 is nonincreasing in n, because children densities sum to the parent density and are nonnegative. Tonelli and the bound show S_n(y)→0 for almost every environment, endpoint and y. Wherever f(y)>0, the conditional digit-prefix probabilities are f_β(y)/f(y); the probability that two independent posterior digit paths of v agree through depth n equals S_n(y)/f(y)^2. Its limit is zero, so the probability the two posterior paths are exactly equal is zero. Unique coding within the assigned cylinder then implies the posterior of v is nonatomic.

Intersect the countably many environment probability-one events over finite blocks, choices of outside endpoint, unknown coordinate and distinct-cylinder assignments. For a realized law from this intersection, conditional on almost every outside endpoint and observation vector, the same nonatomicity holds without fixing a cylinder assignment. Indeed the countably many assignments cover the latent tuples almost surely; on each assignment the conditional marginal of v is nonatomic, and partitioning by the first such assignment only restricts these conditional measures to subevents, which cannot create atoms. The countable mixture of these nonatomic marginals remains nonatomic. All arguments use exact observations.

## 2. The infinite left field cannot create a target atom at a finite future cut

Fix i<j and additionally condition on the hidden X_(i−1). Given this length, the latent variables supporting the observations Y_k, k≤i−1, are conditionally independent of the future latent variables supporting block Y_i,…,Y_(j−1) and the target X_i. This follows from the original iid data separation: the only shared variable is X_(i−1), now known. The statement extends to the infinite σ-field by the standard monotone-class argument. Thus
    Law(X_i | B_j, X_(i−1))
       = Law(X_i | X_(i−1), Y_i,…,Y_(j−1)).
The right side is exactly a finite block conditional law with its left outside endpoint fixed, for one of its unknown latent coordinates. By §1 it is nonatomic almost surely. Disintegrating over X_(i−1) conditional on B_j gives Law(X_i|B_j) as a mixture of nonatomic measures, hence nonatomic almost surely. Intersect over countably many i,j.

Consequently the obstacle is not just the earlier finite-posterior-atom reset: conditioning on all left observations through any finite cut still cannot create a point atom in this critical law. If it could be established that Law(X_i|all Y) has an atom with positive expected mass, that would force a nonvanishing mean total variation lower bound at every finite cut. If exact two-sided recovery held, TV would be one almost surely for every finite cut. Neither two-sided claim is established here; the note identifies a concrete remaining route to a real counterexample rather than declaring one.

Written internal proof, no principal Lean claim.
