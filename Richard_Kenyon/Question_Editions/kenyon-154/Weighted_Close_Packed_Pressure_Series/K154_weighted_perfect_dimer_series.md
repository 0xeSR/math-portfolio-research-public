# K154: exact absolutely convergent perfect-dimer pressure series for periodic color-class-transitive weighted lattices

**Scope.** This supplies a constructive exact series for the close-packed, zero-monomer pressure of any finite-range, positively weighted, bipartite Bravais lattice on compatible growing tori, and more generally any locally finite weighted periodic bipartite graph admitting balanced growing quotients transitive separately on the two colour classes. Existing cubic open-box/tori equality then also identifies the cubic open pressure with this series. This is not a finite elementary expression, a theorem for all nonsymmetric periodic bases, or arbitrary boundary conditions; those must not be claimed resolved by this result. For the exact source see Kenyon, *Pavages aléatoires par dimères* (2001), §8. Classical unweighted matching measure, path-tree moment computation and finite monomer pressure come from Abért–Csikvári–Hubai [1405.6740](https://arxiv.org/abs/1405.6740); Csikvári [1407.5409](https://arxiv.org/abs/1407.5409), Theorems 1.8/1.9, gives the unweighted vertex-transitive perfect-matching continuity and small-root estimate, so no independent priority claim for those results. The extra here is a direct weighted bound, explicit zero-monomer moment series, computable remainder, and finite-torus rate.

## 1. Uniform weighted small-root bound

Let G be a finite bipartite graph with 2n vertices, equal colour-class sizes and positive edge weights w_e. For the purposes here assume G has a perfect matching (this follows automatically for regular positive weighted transitive graphs by weighted Hall: all incident weight sums equal, so any subset of one side must have at least as many neighbours). Let the weighted graph automorphisms act transitively on each class separately, so each vertex has the same weighted incident degree D_w>0: the two class constants agree by double counting weights. Let Q(t)=∑_M t^{|M|}∏_{e∈M} w_e. The monomer probabilities at all vertices under the Gibbs matching measure with activity t agree, even across the two classes, because a matching has the same number of uncovered vertices on each class. Write 1−p(t) for this common probability.

**Opposite-class monomer correlation.** For u,v in different classes,

    Q_G(t) Q_{G\{u,v}}(t) ≥ Q_{G\u}(t) Q_{G\v}(t).

Proof by weighted injection. Start with red matching R avoiding u, blue matching B avoiding v. Consider the alternating path component of u in their union as a coloured multigraph. If u is isolated do nothing. Otherwise u is a degree-one endpoint with blue edge. It cannot contain v: v has at most one red edge, and an alternating path whose endpoints use different colours has even length, whereas any u-to-v path has odd length by bipartiteness. Swap red and blue along the component containing u. The result has blue avoiding both u and v and red unrestricted. The transformation preserves the multiset of all coloured-uncoloured edge occurrences, and thus product weight, and is injective by reversing the swap on the component of u (isolated u is harmless). Shared red/blue edges form degree-two closed components and cannot meet an endpoint of the path. This proves the inequality exactly.

For edge uv, the probability of its presence is t w_uv times the probability that u and v are both unmatched, by removing the edge. The inequality just proved gives P(uv present) ≥ t w_uv (1−p)^2. Summing incident edges at any vertex gives

    p(t) ≥ t D_w (1−p(t))²;
    t(1−p(t))² ≤ 1/D_w.                         (1)

The weighted Heilmann–Lieb real-root theorem gives Q(t)=∏_{j=1}^n(1+γ_j t), all γ_j>0 since there is a perfect matching. These γ_j are squares of the nonzero real roots of the weighted matching polynomial, one from each ± pair. Differentiating Q gives

    1−p(t) = (1/n)∑_{j=1}^n (1+tγ_j)^−1.

For any x>0, choosing t=1/x and restricting the sum to γ_j≤x, (1) implies

    (1/n)#{j:γ_j≤x} ≤ 2√(x/D_w).               (2)

Thus the normalized matching-root measure σ_G on the 2n signed square roots satisfies σ_G([-s,s])≤2s/√D_w. This does not require invariant probabilities of individual edge orbits, only equality of vertex monomer probabilities and weighted degree. For general nonsymmetric periodic graphs this equality is not automatic.

## 2. Exact moments and explicit perfect-matching series

Let ∆ bound the ordinary degree and let W bound all edge weights, choose A=∆²W>0. The weighted matching-root measure is supported on [−√A,√A]: each root is a path-tree adjacency eigenvalue (or use weighted Heilmann–Lieb root bound), and the weighted path-tree adjacency has edge matrix element √w_e and row sum ≤∆√W. For completeness, the local moment formula follows by matching recursion. With μ_G(z)=∑_M (−1)^|M| (∏w_e) z^{2n−2|M|}, deletion at v yields

    μ_G/μ_{G−v}= z−∑_{u∼v} w_uv μ_{G−{u,v}}/μ_{G−v}.

This equals the root-resolvent denominator for the finite self-avoiding-path tree rooted at v: subtrees along child u correspond exactly to the graph G−v rooted at u, and root Schur complement uses √w squared. Induction over graph size establishes μ_{G−v}(z)/μ_G(z)=(zI−A_path)^−1_{root,root} as a rational identity. Also μ'_G(z)=∑_v μ_{G−v}(z) by counting unoccupied vertices in each matching term. Expanding μ'_G/μ_G at infinity gives the normalized matching-root moments as the average of the root adjacency closed-walk moments on the self-avoiding-path trees. A length 2j closed walk in a tree traverses each physical edge equally often in each direction, so its weight is a product of integer powers of the input w_e; the moment is exactly finite rational arithmetic for rational weights. No infinite tree needs to be constructed beyond depth j.

Define a_k(G)=∫(1−x²/A)^k dσ_G(x). These coefficients lie in [0,1] and are exactly computable finite combinations of moments through order 2k. Write U=x²/A. Its CDF obeys F_U(u)≤C√u for all u≥0, with C=2√(A/D_w), by (2). Then for k≥1,

    a_k(G) ≤ E exp(−kU)
            = k ∫_0^∞ e^(−ku) F_U(u)du
            ≤ C Γ(3/2)/√k = √(π A/D_w)/√k.     (3)

Here the exchange of the integral follows from exp(−kU)=∫_U^∞k exp(−ku)du and Tonelli. Since every γ_j>0, the perfect-matching partition function Z_pm = ∏γ_j, and its per-vertex log is

    h(G) = (1/(2n)) log Z_pm
         = 1/2 ∫ log(x²) dσ_G(x)
         = 1/2 log A − 1/2 ∑_{k=1}^∞ a_k(G)/k. (4)

The last equality is the nonnegative geometric logarithm expansion of −log(1−(1−U)) followed by Tonelli. By (3) its remainder is positive and explicitly bounded, with S_K(G)=1/2 log A−1/2∑_{k=1}^K a_k(G)/k and K≥1:

    0 ≤ S_K(G)−h(G) ≤ √(π A/(D_w K)).          (5)

Indeed ∑_{k>K} k^(−3/2)≤2/√K. This supplies a computable rapidly described convergent series in exact rational moments and elementary constants for the close-packed pressure, unlike the finite positive monomer activity formula whose geometric remainder is not uniform as monomer weight decreases to zero.

## 3. Infinite periodic pressure and finite size control

For a finite-range positively weighted periodic graph L with growing finite balanced torus quotients G_N having colour-class-transitive automorphisms, for each fixed k the root path-tree moments through order 2k equal the weighted infinite local moments once the quotient has injective graph neighbourhoods up to depth k+1. Uniform average over the finitely many root types is understood. Let a_k denote their eventual common value. Then (3) holds for a_k; let S_K be the finite expression above, and h∞ its convergent infinite series. For torus G_N whose radius-(K+1) neighborhoods agree with L, S_K(G_N)=S_K, and (5) applied both to G_N and to h∞ gives

    |h(G_N)−h∞| ≤ √(π A/(D_w K)).              (6)

For example, on Z^d with a finite symmetric displacement set of sup norm ≤R, positive weights w_s=w_−s, bipartition given by a mod-two linear character taking value 1 on every displacement, use even N>2R(K+1). Every quotient then has the appropriate bipartition, translation-invariant weights, and positive weighted degree D_w=∑_s w_s. Its finite pressure converges with O(N^(−1/2)) bound. If the graph has multiple connected components, the same proof applies because translations remain transitive and each component regular; the weighted Hall condition still holds. Lattice path-tree moments can be computed by finite enumeration to depth K (all weights rational, moment combinations rational) and log/π can be bounded by rational intervals. In particular, this includes ordinary cubic dimers of every positive axis weight as in the previous K154 box/tori cap. Equation (6) is an exact effective all-accuracy representation, not a claim to have numerically evaluated a closed-form constant, and not a solution for arbitrary non-transitive weighted lattices. The analytical construction and weighted injection are written proofs, not principal Lean formalization.

## Exact-source comparison

Original lecture [author-site PDF, §8, printed p. 103](https://www.cmls.polytechnique.fr/xups/xups01.03.pdf#page=13) asks how to count perfect matchings on a lattice embedded in three-dimensional space. It does **not** explicitly specify the cubic lattice, a bipartite lattice, a Bravais lattice, or arbitrary versus particular lattices. Its preceding p. 92 describes orientation-dependent activity and treats the computation of large-system partition-function asymptotics as the statistical-mechanics target; §6 uses precisely the leading per-site partition-function limit on periodic tori. Consequently (4)–(6) is a full effective answer for the familiar three-dimensional positively axis-weighted cubic model (indeed for every finite-range bipartite Bravais model and the stated color-class-transitive periodic extension), with exact leading pressure in the same convention and a finite-size error. It is much more specific than mere existence or finite enumeration. However, a completely unrestricted lattice interpretation includes non-bipartite or non-color-class-transitive crystals, for which the present proof fails at (1); neither exact finite enumeration nor a countable approximating sequence without a certified error fixes that distinction. Do not label K154 unconditionally fully resolved in this broader source scope, and do not claim that all asymptotic expansions, phase laws, or exact constant closed forms have been derived. The existing cubic open-box theorem transfers this formula to cubic boxes; arbitrary nonsymmetric shape or boundary ensembles not asserted.
