# K239: unconditional logarithmic-average bounds for the area distribution

Let P be the limiting probability law of the translation class of a planar square-grid spanning unicycle, A its enclosed face count, L its perimeter. Then
  3/(2π) ≤ liminf_{K→∞} (1/log K) Σ_{k≤K} k P(A=k)
           ≤ limsup_{K→∞} (1/log K) Σ_{k≤K} k P(A=k) ≤ 2/π.
These quantitative, unconditional statements do not establish the pointwise K^-2 mass prediction.

## 1. Exact translation-difference identity

For each translation class C set w(C)=P(C)/8, the infinite UST probability of containing the path produced by deleting a prescribed edge of C. Let S(C) be the finite set of enclosed dual faces. Put
 D(z)=Σ_C w(C)|S(C) \ (S(C)-z)|.
Then D(z)=R_eff(0,z)/2 = (1/(2π)) log|z|+O(1) for |z|≥1 and D(0)=0.

Indeed, in a finite simply connected box the complement of a primal unicycle is a dual two-component forest, with the finite component S, and the all-minors matrix-tree identity gives the measure of separating 0 and z under mass 1/τ (where τ is the primal tree count) exactly R_eff^box(0,z) on the grounded dual lattice. The two directions of separation have equal total mass in the infinite translation-invariant limit: each shape can be positioned in exactly |S \ (S-z)| ways to cover the first but not the second face, and in the same number of ways in the reverse direction. To pass to the infinite lattice, every separating polygon must cross a fixed finite dual path between 0 and z. For each of its primal crossing edges e, deletion gives the unique UST path between the neighboring endpoints of e. In increasing boxes the finite free UST marginals converge locally to the connected square-lattice infinite UST. The event that the endpoints are joined inside an arbitrary fixed radius is a finite-edge event; its probability in the infinite tree increases to one. Hence the finite-box measures of crossing polygons exceeding radius N are bounded by a finite sum of local disconnection probabilities, whose iterated limsup tends to zero. Bounded shapes pass by ordinary local convergence. Grounded dual resistance tends to the infinite potential-kernel resistance, normalized as R_eff(0,z)=π^{-1}log|z|+O(1). This establishes the identity without the manuscript's speculative annular comparison.

## 2. Upper bound

Average z uniformly in an integer square Q_R of side 2R+1, with N=(2R+1)^2 points. For any fixed finite set S, Σ_{z∈Q_R}|S∩(S-z)|≤|S|², since each ordered pair of points determines one shift. Thus for A=|S|≤K,
 (1/N)Σ_{z∈Q_R}|S \ (S-z)| ≥ A(1-K/N).
With R=ceil(√K log K), the right factor tends to one. The exact identity gives
 (1-K/N) Σ_{C:A≤K} w(C) A
 ≤ (1/N)Σ_z D(z)
 ≤ (1/(2π))log R+O(1).
Multiply by eight, divide by log K, and use log R=(1/2)log K+o(log K): limsup ≤2/π.

## 3. Lower bound, using a standard LERW escape exponent

For any neighbor pair e in the infinite tree the chance that no path between its endpoints lies in a disk of radius r centered at e is at most Cr^{-3/4}. To see the upper bound, replace the infinite outside of that disk by a wired boundary: stochastic domination of the inside edges by the original tree ensures that an increasing local connectivity event is least likely under full wiring. This is the standard UST boundary-condition comparison via determinantal subspace domination (Lyons, Determinantal probability measures, arXiv:math/0204325, Theorem 6.2). In the wired disk run Wilson's algorithm from one endpoint to the wired root, producing a radial LERW, then from the neighboring endpoint. If the second walk hits the first branch before exiting, the two endpoints are joined inside. So local disconnection is bounded by the chance that a neighboring-start random walk exits without meeting the independently sampled first LERW. Averaging the four neighbors is precisely Lawler–Viklund, Convergence of loop-erased random walk in the natural parametrization, arXiv:1603.05203, Proposition 6.14; each neighbor is bounded by four times this average. Replacing the disk radius by a fixed factor absorbs center and boundary conventions. This proves the stated r^{-3/4} upper bound.

For fixed e, all cycles containing e can be identified with the possible simple UST paths between its endpoints, when that path is not e itself. These events are pairwise disjoint. A cycle of area >K must have Euclidean diameter >c√K and therefore leave a disk of radius c'√K centered at e. Summing the probability w(C) over all positioned such cycles containing e is bounded by the local disconnection probability C K^{-3/8}. Sum over two reference primal edges e (one horizontal, one vertical); a translation class of perimeter L contains exactly L translates passing through the two reference edges, counting them with orientations separately by horizontal/vertical type. Thus
 Σ_{C:A>K} w(C)L(C) ≤ C K^{-3/8}.

For any integer shift z, telescoping along unit steps gives
 |S \ (S-z)|≤ ||z||_1 L(C).
For a horizontal unit step, the count of points leaving is at most the number of horizontal-direction boundary adjacencies, bounded by perimeter; analogous for vertical. Symmetric-difference triangle inequality yields the general shift bound. Choose the single shift z=(floor(K^{3/8}),0). Split D(z) into A≤K and A>K:
 D(z) ≤ Σ_{C:A≤K} w(C) A + ||z||_1 Σ_{C:A>K} w(C)L(C)
      ≤ Σ_{C:A≤K} w(C) A + O(1).
Since D(z)=(1/(2π)) log|z|+O(1), multiply by eight and use log|z|=(3/8)log K+o(1). This gives the liminf ≥3/(2π).

The source long-tail conjecture is KKW arXiv:1203.4858v1 p.3. The new logarithmic-average bracket is weaker than a complete area-mass asymptotic; the conjectured 2/π coefficient is the proven upper endpoint only. No claim of full Lean verification or literature priority.

Corollary: P(A≥K)=O(log K/K). Indeed for the dyadic shells 2^jK≤A<2^{j+1}K, the shell probability is bounded by (2^jK)^{-1}Σ_{k≤2^{j+1}K} kP(A=k)≤C(2^jK)^{-1}log(2^{j+1}K). Summing over j≥0 gives the claimed unconditional near-conjectural tail upper bound, within a logarithmic factor of K^-1.
