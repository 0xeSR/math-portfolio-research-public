# K154: general finite-range periodic bipartite dimers — exact computable close-packed pressure via finite-dimensional gauge minimization

**Scope.** All periodic finite-range *bipartite* weighted lattices (arbitrary finite basis, multiple orbits, no vertex transitivity) on growing compatible tori; positive rational activities on present edges, zero activities handled by deleting edges. The conclusion is explicit arbitrarily accurate two-sided pressure enclosure, not an elementary formula, full boundary-law classification, or extension to arbitrary nonbipartite crystals. Source Kenyon §8 p.103 asks how to count matchings on a lattice in R³, not specifying a particular graph; preceding p.92 and §6 define the leading per-site pressure as the statistical-mechanical target, and use periodic tori. This theorem covers the conventional cubic model and arbitrary finite-range periodic bipartite crystals without an orbit symmetry assumption. Prior work: Friedland–Peled [math/0402009](https://arxiv.org/abs/math/0402009) gives effective cubic dimer entropy; Csikvári [1407.5409](https://arxiv.org/abs/1407.5409) gives vertex-/class-transitive root-tail continuity, not arbitrary finite unit-cell gauges. Standard finite monomer activity block bound and matching-correlation argument used below are credited, no priority claim before separate literature audit.

## 1. Periodic graph reductions

The graph has m=2r vertices per fundamental cell, r black and r white, located in a finite basis over Z^d; pass to an enlarged cell to make the bipartition periodic if necessary. There are finitely many edge types e=(i,j,s) of positive activity w_e between type i at cell x and type j at cell x+s, with s∈Z^d of bounded norm; distinguish parallel edges. For sufficiently large tori N (each coordinate side a multiple of the chosen period) edge translates are distinct, and each fixed edge type forms a matching of all cells between its two different colour types. If the periodic colour classes are unbalanced there are no perfect matchings on these tori and the partition function is identically zero, so we may suppose balanced. Let H be the finite bipartite multigraph of type-edge incidences, forgetting displacement but preserving weights and distinguishing edge types.

If H has no perfect matching then no periodic torus has a perfect matching: projecting any perfect matching of G_N by dividing edge type counts by its number of cells yields a nonnegative fractional perfect matching in H. By the bipartite matching polytope theorem (or elementary repeated Hall decomposition), each such fractional vector is a convex combination of incidence vectors of perfect matchings of H. In particular every type occurring with positive count belongs to a perfect matching of H. Conversely any perfect matching π of H lifts to the torus by including the complete periodic translates of its r chosen type edges: distinct types are disjoint, and each side of a fixed type edge is covered by the translation bijection on cells. Thus we can test H for a perfect matching, and then delete every type edge not supported on one. This deletes no perfect matching of any torus. In the remainder every type edge belongs to at least one H-perfect matching and H has at least one fixed perfect matching π. (For the nontrivial case below r≥1.)

Let E=number of retained edge types, D=max graph degree, W=max w_e, w_*=min w_e>0, and

   c=(∏_{e∈π} w_e)^(1/r)>0.                   (1)

All are effectively computable; using w_* instead of c in all bounds is sufficient.

## 2. Gauge optimization at positive matching activity

Set a=(a_i)_{i=1}^m in S={Σ a_i=0}; scale each edge of type e=(i,j,s) to w'_e=w_e exp(a_i+a_j). This preserves the exact weight of **every torus perfect matching** since each vertex occurs once, hence the global gauge factor is exp(number of cells × Σa_i)=1. Let t>0 and Q_N(t,a)=∑_M t^{|M|}∏_{e∈M}w'_e, the monomer-dimer partition function of the pruned torus. Define

   P_N(t,a)= (1/|V(G_N)|) log Q_N(t,a),
   F_N(t)= min_{a∈S} P_N(t,a).

These are convex in a. The minimum is attained after modding out the linear gauge kernel K₀={a∈S: a_i+a_j=0 for all retained edges}. Indeed set a=0 for an upper bound P_N(t,0)≤U(t)=(E/m) log(1+tW) by summing all edge subsets. Each type e gives a matching family of one independent edge per cell, so

   P_N(t,a) ≥ (1/m) log(1+t w_e exp(a_i+a_j)).  (2)

Thus throughout the sublevel P_N(t,a)≤U(t), every edge sum satisfies a_i+a_j ≤ B(t), where one can choose the positive explicit bound

   B(t)=1+ E log(1+tW)+|log(t w_*)|.

Every edge type e belongs to an H-perfect matching π_e; sum_{f∈π_e}(a_{i(f)}+a_{j(f)})=Σ_i a_i=0. Hence every edge sum is ≥−(r−1)B(t), so every magnitude is ≤r B(t). The linear map a↦(a_i+a_j)_e has kernel K₀. Restrict to a∈S∩K₀^⊥ where it is injective and has a finite norm inverse on its range. A computable rational constant C_H satisfying ||a||∞≤C_H max_e|a_i+a_j| follows by exact row reduction of this finite rational matrix (invert a nonsingular coordinate minor after constructing a rational basis of S∩K₀^⊥). Consequently all such sublevel gauges in this section are in the explicit compact cube ||a||∞≤C_H r B(t). Shifting along K₀ has no effect on any weighted partition function. The compactness argument and minimizer apply uniformly to every sufficiently large torus. Over any compact t interval, replace B by the maximum easily bounded over that interval. At some optimal a, stationarity in S gives all m derivatives with respect to a_i equal. The derivative equals (1/m) P(a vertex of type i is matched), by periodic translation and differentiating log Q; global gauge constraints imply equality of all these probabilities. Write the common matched probability p and monomer probability q=1−p, potentially depending on t,N and gauge optimum. This conclusion does not rely on differentiating algorithms or uniqueness of optimal gauges.

## 3. Uniform error as monomer activity vanishes

Use the weighted opposite-colour monomer-correlation inequality proved via an elementary alternating path swap in `../Weighted_Close_Packed_Pressure_Series/K154_weighted_perfect_dimer_series.md`, §1. At an optimum, for any edge uv in the torus, P(uv present)=t w'_{uv} P(u,v unmatched)≥ t w'_{uv} q². Sum just over the edges of the fixed periodic perfect matching which lifts π. Their total inclusion probability is at most the expected total number of matching edges = p |V|/2. Moreover the geometric mean of their weights equals c in (1), as their combined gauge exponent vanishes. By AM–GM the sum of their weights is ≥c|V|/2. Therefore

   p ≥ t c q²,       q ≤ 1/√(ct).             (3)

Define s=log t and g_N(s)=F_N(e^s)−s/2. Every fixed-gauge function P_N(e^s,a) is convex and 1/2-Lipschitz in s because its derivative lies between 0 and 1/2. Their infimum over a is also 1/2-Lipschitz (no compactness needed for this bound), hence g_N Lipschitz on bounded intervals and absolutely continuous, differentiable almost everywhere. At any differentiability point s of g_N, choose any optimizing gauge a_* at s. The difference of the smooth fixed-a_* function P_N(e^·,a_*)−·/2 and g_N is nonnegative and zero at s, so its derivative vanishes there. Accordingly g_N'(s)=(p−1)/2=−q/2 at every differentiability point, and (3) implies

   −e^(−s/2)/(2√c) ≤ g_N'(s) ≤0.

As s→∞, g_N(s) tends to h_N=(1/|V|)log Z_pm(G_N): the perfect-matching contribution alone gives g_N(s)≥h_N for every a, while using gauge a=0 bounds g_N(s) above by a finite polynomial in e^−s after normalizing by t^{|V|/2}; this upper bound tends to h_N. Integrating the derivative gives uniform exact estimate

   0 ≤ F_N(t) − ½ log t − h_N ≤ 1/√(ct).      (4)

No uniform matching-root tail for the original nonsymmetric weights was presumed or used. Optimization is essential; for arbitrary graph sequences, one gauge variable per vertex would not be a finite local calculation. Here the fixed finite unit cell and (2) avoid precisely that obstruction.

## 4. Computing the optimum of infinite-volume positive-monomer pressure

Fix t>0 and the uniform compact gauge set C={a∈S∩K₀^⊥:||a||∞≤C_H rB(t)}. All finite-tori minimizers lie there. For a block of L×···×L full cells, let P_L^o(t,a) be log of the ordinary induced finite matching partition sum per vertex (monomers weight 1). For any fixed gauge, cutting a large torus into disjoint L-cell cubes and possibly residual singleton cells/vertices, delete cross-block edges in each matching. Conversely any collection of internal matchings is valid without crossing edges. Deletion records the crossing edges and the internal matchings injectively. Ignoring compatibility gives an extra factor ∏_{crossing e}(1+t w'_e). For e-orbits of displacement s, the fraction crossing among full L-cubes is at most ||s||_1/L by the elementary union bound on coordinate cuts (trivial bound if L small), and residual volume fraction tends to zero as N→∞. Fix R_1=max_e||s||_1 and W_C=W exp(2 C_H rB(t)). It follows, uniformly on C, that for large tori

   P_L^o(t,a) ≤ liminf_N P_N(t,a) ≤ limsup_N P_N(t,a)
                 ≤ P_L^o(t,a) + (E/m)(R_1/L) log(1+t W_C).

More precisely lower and upper errors before N→∞ include O_L(1/N), uniformly on C by the elementary global upper bound with W_C. Sending L→∞ gives existence and uniform convergence of P_N(t,a) on C to P(t,a). To see uniform convergence without assuming it, for every L the same finite lower/upper estimates hold simultaneously for all a∈C, with asymptotic residual error independent of a. Thus all large tori differ by at most 2×residual + common seam bound uniformly, forming a Cauchy family. The limit P(t,a) satisfies the displayed enclosure. Compactness yields

   F(t)=lim_N F_N(t)= min_{a∈C} P(t,a),
   L_L(t) ≤ F(t) ≤ L_L(t)+E_L(t),             (5)

where L_L(t)=min_{a∈C}P_L^o(t,a) and E_L(t)=(E/m)(R_1/L) log(1+t W_C).

This minimum is effectively computable: all rational-input finite partition sums are polynomials in exp(a_i) with positive coefficients, and can be evaluated with certified rational intervals. A finite mesh on the compact rational linear section provides upper and lower approximations. Explicit Lipschitz bound ||∇_a P_L^o||_1 ≤ 1 follows since each coefficient derivative counts matched vertices of its type divided by total vertices; total expected matched fraction is at most 1. Therefore mesh error in sup norm directly bounds the optimum. One can choose a slightly larger rational compact polytope from rational upper bounds on C_H rB(t), which contains all minimizers; equations (4)–(5) remain valid with the larger W_C. This avoids issues of comparing exact transcendental endpoints of the compact box. A rational grid in a rational basis of the section and polyhedral clipping/vertex triangulation gives exact finite covering at any chosen radius. No complexity claim is made; state counts may be exponentially large.

## 5. Exact close-packed pressure formula and finite enclosure

By (4), for all large N the number h_N lies between F_N(t)−1/2 log t−1/√(ct) and F_N(t)−1/2 log t. Taking limits with (5) and then t→∞ shows limsup_N h_N−liminf_N h_N≤1/√(ct) for arbitrary t, hence convergence to h. Its explicit all-accuracy enclosure is

   L_L(t) − ½ log t − 1/√(ct)
      ≤ h ≤ L_L(t) − ½ log t + E_L(t),         (6)

plus any desired certified numerical error from finite minimization. Given tolerance ε>0 choose rational t≥9/(c ε²) and L≥3(E/m)R_1 log(1+t W_C)/ε, and approximate the finite scalar minimum within ε/3 (or use rational upper bounds on these quantities). This computes h by a finite algorithm on an arbitrary finite-range periodic bipartite weighted unit cell, including the no-perfect-matching case detected in §1. Equation (6) is a direct exact convergent representation of the thermodynamic pressure, not just a sequence of lower bounds or a finite counting routine.

The standard cubic open/periodic equality proved in the earlier K154 cap theorem also transfers this pressure to the ordinary cubic open boxes with positive coordinate weights. For arbitrary periodic graph unit cells, arbitrary open-boundary conditions remain outside scope (absence of torus-compatible cuts can change feasibility). For non-bipartite lattices neither the type matching projection nor positive opposite-colour monomer correlation is available in this proof. Thus the original source has a complete effective answer throughout the full periodic bipartite thermodynamic setting, but an unrestricted-all-lattices status would still require nonbipartite coverage. Principal theorem written, not Lean-formalized.

**Periodic coloring clarification.** The stated assumptions use a unit cell with periodic color types. For a connected periodic bipartite graph, doubling each period makes its coloring invariant. For disconnected periodic graphs, in each connected component of the finite type quotient choose a base type; displacements of closed type walks based there form a subgroup L≤Z^d, and the length parity of such walks is a character L→Z/2 because every zero-displacement closed lift has even length. Using Smith normal form choose a common coarse period N divisible by twice the nonzero Smith invariants of all such subgroups, so L∩NZ^d⊂2L for each. Every closed type walk whose displacement vanishes in that enlarged torus then has even length. The finite enlarged quotient is bipartite, and its coloring lifts periodically. This justifies passing to a compatible finite cell even in the disconnected setting; balance and type perfect-matching support are then checked as in §1.
