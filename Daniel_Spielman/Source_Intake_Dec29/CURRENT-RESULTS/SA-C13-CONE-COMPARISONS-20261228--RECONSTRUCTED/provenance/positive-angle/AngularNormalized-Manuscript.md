# A quantitative Gaussian frontier theorem for normalized cone-image directions

**Sai Suhas Rangineeni**

## Abstract

For a closed set K in R^m, a closed convex cone C in R^n with positive ambient Gaussian solid angle Θ, and a matrix A formed by perturbing a center of Frobenius norm at most one by independent N(0,σ²) entries, 0<σ≤1, consider the event that there is a nonzero Ax in C for unit x in K, but every such normalized nonzero image Ax/||Ax|| is within εΘ of the ambient frontier of C. Its probability is at most

    [256 m(m+1)(n+1) + mn] sqrt(ε/σ).

This proves a repaired angular-direction version of the second inequality in Spielman–Teng Conjecture 13; it is not the literal unnormalized statement and gives exponent 1/2 rather than a sharp linear ε exponent. The result includes all nonzero image directions of any closed input cone and is uniform over all positive solid angles.

## 1. The source question and scope

Spielman and Teng, *Smoothed Analysis of Algorithms and Heuristics*, Conjecture 13 (p.49 of the author PDF), asks for polynomial-dimensional power-law Gaussian bounds on two conic intersection events. The second concerns nonempty intersection of A K with C when the entire intersection is contained in the εΘ-neighborhood of C's boundary. The source has input dimension n and output dimension m; our symbols are reversed. Its literal unnormalized cone statement and zero-angle degeneracy are not handled by this repair; separate historical counterexample package records those.

Here we define angle as ambient standard Gaussian solid angle, require Θ>0, exclude zero images from the direction normalization, and replace the intersection by its unit image directions. For a closed input cone, any nonzero image of any input can be obtained as a positive scalar multiple of a unit-input image. Thus this is precisely the angular normalized intersection interpretation, with distance from unit image directions to the ambient frontier of the output cone.

## 2. Capped angular theorem

**Theorem 1.** Under the previous cone assumptions, arbitrary deterministic center, σ>0, R≥1, the probability of the angular event and ||A||_F≤R is at most

    128 m(m+1)(n+1) R ε / sqrt(2π σ²).

**Proof.** The accompanying unit-frontier manuscript establishes a signed-line shallow estimate. It uses an interior direction with closed dual margin δ=Θ/[16(n+1)] and bounds the event with a unit-input feasible witness but no unit-input image of dual margin 2 R εΘ by the displayed bound.

To apply that estimate, suppose a deep unit-input image w exists. Its entire open ball of radius 2 R εΘ is contained in C, so every frontier point is distant at least 2 R εΘ. Such a w is nonzero if C is proper in the sense C≠R^n: the existence of a nonzero dual vector contradicts positive dual margin at zero. If the frontier is empty, the angular event already fails at the required hit. In the remaining case choose a frontier point within εΘ of w/||w|| as demanded by the angular event. Frontier membership is invariant under positive dilations of the cone. Multiplying the point by ||w|| gives distance to w at most ||w|| εΘ ≤ R εΘ, contradiction. The Lean proof also handles a possible zero deep witness directly, using the known frontier and its arbitrary positive contractions to reach the contradiction. Hence the angular event lies inside the signed-line shallow event. ∎

## 3. Removal of the matrix norm cap

**Theorem 2.** Under the Abstract assumptions, the claimed bound holds.

**Proof.** Set q=sqrt(ε/σ), d=mn, B=256m(m+1)(n+1). If q≥1 the claim follows from probability at most one. Otherwise put R=2/q≥2. The capped probability by Theorem 1 is at most B q. On ||A||_F>R, writing A=a+G with ||a||_F≤1, the triangle inequality shows ||G||_F>R/2. The exact Gaussian Frobenius second moment equals dσ²; Markov thus bounds the complement of the cap by dσ² q²≤d q. A union bound proves the claim. ∎

## 4. Measurability and formal scope

The Lean measure bound is valid as an outer-measure inequality without needing measurability of the angular event. The event is in fact Borel. On compact unit-input section of closed K, restrict prospective nonzero hit witnesses by ||Ax||≥1/j. A continuous closed condition on this compact witness set projects to a closed matrix condition. Taking the countable union over j gives the nonzero hit event. When the ambient frontier is nonempty, its distance function is continuous and nearest points exist; a violating unit-input nonzero hit has frontier distance strictly larger than εΘ. Restrict again by ||Ax||≥1/j and distance at least εΘ+1/k and take countable unions of compact witness projections. In the empty-frontier case the angular event is empty. This Borel observation and the extension at ε=0 by monotonicity and letting positive ε decrease are mathematical remarks, not additional Lean endpoints.

## 5. Prior screen, source and verification

Source: D. A. Spielman and S.-H. Teng, https://www.cs.yale.edu/homes/spielman/PAPERS/focmSmoothed.pdf#page=49, Conjecture 13. The source's two inequalities cannot simply be assumed to follow from Gaussian convex body surface area, since the intersection image varies with the random matrix. Targeted exact-conjecture and normalized conic boundary searches identified no direct prior match to this particular arbitrary-input-cone, noncentral Gaussian, solid-angle-relative image-direction statement. Relevant prior: D. Amelunxen and P. Bürgisser, *Probabilistic analysis of the Grassmann condition number*, https://arxiv.org/abs/1112.2603 (centered Gaussian random subspaces intersecting a regular cone); their *A Coordinate-Free Condition Number for Convex Programming*, https://arxiv.org/abs/1105.4049, relates Grassmann and Renegar condition numbers. P. Bürgisser, *Smoothed Analysis of Condition Numbers*, ICM 2010, https://www3.math.tu-berlin.de/algebra/work/pbuerg-icm2010.pdf, describes the related open smooth semidefinite conditioning direction. Bürgisser–Cucker–Lotz, https://arxiv.org/abs/0803.0925, studies spherical cap perturbations for linear programming. Those statements differ from this two-cone noncentral angular event; absence of a located exact match is not a priority guarantee. Reconstruction of the prior historical proof scope, not a new historical count.

Lean 4.29.0-rc4, Mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1. Exact formal endpoints: C13Repair.angular_frontier_capped_gaussian and C13Repair.angular_frontier_gaussian. Auxiliary exact moment tail: C13Repair.gaussian_frob_tail. All six reconstructed modules checked directly with standard axioms only (propext, Classical.choice, Quot.sound), against pinned checked dependencies. Twelve-module complete local source closure included, with a fresh replay script; a complete isolated replay of this new packet has not yet been performed. No external unproved geometric premise.

**AI disclosure.** AI assisted proof reconstruction, formalization, source checking, and manuscript drafting. Formal endpoints have been kernel checked; historical interpretation and novelty are subject to independent scholarly review.
