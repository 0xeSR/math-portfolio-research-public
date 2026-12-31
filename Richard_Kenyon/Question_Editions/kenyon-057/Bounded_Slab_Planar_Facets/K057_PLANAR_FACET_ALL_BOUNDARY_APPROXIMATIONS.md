# K057: all uniformly bounded-slab planar-facet approximations have vanishing mean-centered area fluctuations

## Status and original source

Richard Kenyon, *Height fluctuations in the honeycomb dimer model*, arXiv:math-ph/0405052v2 (primary PDF here `K057_Kenyon_primary.pdf`), §1.2.1 and §1.2.3, p6 immediately after Theorem 1.4. He considers a smooth wire projecting to the boundary of a planar domain, admissible nearest-neighbor stepped-surface wires converging to it, and asks about height fluctuations in the presence of facets, i.e. regions where one slope probability is one. Theorem 1.4 uses macroscopic-shape centering and special boundary approximations and excludes facets. The original open question is not a single explicitly quantified conjecture of universal mean-centered convergence. The existing one-layer negative example disproves a boundary-independent shape-centered law even for O(n^-1) wire approximation, but proves mean-centered vanishing only for its two concrete families. The theorem below extends mean-centered vanishing to *every* admissible O(n^-1) approximation of a smooth wire lying in a coordinate plane, with no regularity of its microscopic layer profiles, no uniform bridge shape, and no assumption on number of liquid or frozen components in the discrete approximations. It gives an explicit estimate in slab thickness and boundary count. It does not cover a mixed macroscopic liquid/facet domain or arbitrary rates of wire approximation.

## Theorem

Consider uniform honeycomb lozenge tilings of a finite triangulated lattice disk of diameter O(n) whose boundary vertices carry admissible deterministic heights. Use lattice (unscaled) cube heights, after the triangular lattice coordinate change below. Suppose the wire lies between two horizontal coordinate planes whose separation is K_n lattice units, with K_n a nonnegative integer; write B_n for the number of lattice boundary vertices. Let X_n denote the microscopic height minus its actual expectation, linearly interpolated on projected elementary triangles after macroscopic scaling by 1/n and extended by zero outside the disk. Then for every bounded measurable real or complex area test ψ,

    || ∫ ψ X_n ||_2 ≤ C ||ψ||∞ K_n sqrt(B_n) / n.

Here the absolute geometric constant C depends only on the diameter bound and the fixed lattice coordinate convention. The analogous Kenyon microscopic height is a fixed multiple of this field (and possibly an additive deterministic affine function eliminated by centering). Hence if K_n sqrt(B_n)/n→0, the field vanishes in L² tests and in L²(H^{-s}) on a common larger flat torus for every s>1.

In particular for any smooth limiting wire lying in a coordinate plane, any admissible simple lattice wire within Hausdorff distance O(n^-1) has K_n=O(1), B_n=O(n), so the centered field vanishes at rate O(n^-1/2) for all bounded area tests. The macroscopic height shape is the planar facet. This covers arbitrary admissible microscopic boundary patterns satisfying that approximation rate. More generally B_n=O(n), K_n=o(√n) suffices; this does not require all boundaries to be smooth at lattice scale.

## 1. Height coordinates, lattice law and deterministic geometry

Project a stepped surface in the (1,1,1) direction to coordinates X=x-z, Y=y-z as in the existing K057 manuscript; here all coordinates are in microscopic lattice units before final dilation. Set (X,Y)=(i,i-j), H=-z. Along three directed triangular lattice unit vectors (1,0),(0,-1),(1,1) in (i,j) coordinates, H increments are zero or one: these correspond to the physical projected diagonal (1,1), Y direction (0,1), and X direction (1,0), respectively. This follows by traversing the horizontal coordinate squares or the vertical-wall edges; conversely the admissible height-step assignments satisfying the fixed boundary give exactly lozenge tilings. This is the same directed-height convention as K057 §3, after permuting directions. A horizontal row is monotone in H. Every connected row interval ends at boundary values. Thus if boundary heights lie in [m,m+K] every height and every feasible conditional row height lies in that interval. This is a maximum principle using only horizontal segments, not probabilistic limit shape theory.

The height assignments form a finite lattice under coordinatewise min/max. Uniform measure satisfies FKG positive association for increasing functions (support closed under min/max). For each row i (here row index is the second lattice coordinate), write S_i = Σ_j (H_{j,i}-E H_{j,i}), summing all present vertices in the row, with absent vertices given centered value zero. Boundary vertices contribute zero. Use row indices 0,...,N with 0 and N outside the domain and N=O(n). Write b_i for the number of maximal runs of non-boundary vertices in row i; every such run is flanked by fixed boundary vertices and each can be injected into its immediately preceding boundary vertex. Hence Σ_i b_i ≤ B_n. This holds even if row has multiple pieces; an interior vertex has all lattice neighbors present, so a missing adjacent vertex cannot end an interior run without a boundary vertex.

## 2. Conditional row law and sharper resampling variance

Condition on every row other than row i. In an interior run between pinned endpoints l,r of heights h_l,h_r, write A_j=H_{j,i-1}, B_j=H_{j,i+1}, using the coordinate convention of the existing K057 row proof. The admissible raw bounds are L_j=max(A_{j-1},B_j), U_j=min(A_j,B_{j+1}). Clip them by the fixed endpoints: lower l_j=max(L_j,h_l,h_r−(r−j)) and upper u_j=min(U_j,h_l+(j−l),h_r). The constraints guarantee l_j,u_j nondecreasing in j with increments at most one, and u_j−l_j∈{0,1}. More explicitly the raw profiles are monotone unit-step because each neighboring row is, and U_j−L_j≤1 from same-row unit bounds. Feasibility ensures clipped bounds ordered. The two profiles themselves are admissible independently (all vertical bounds and horizontal unit-step constraints satisfied).

For adjacent free sites, l_{j+1}≥max(A_j,B_{j+1})≥U_j≥u_j=l_j+1. Thus the free binary choices above the lower profile along a consecutive block are a sequence of initial ones followed by zeros, since the lower profile itself rises by one. All q+1 possibilities of a block of q sites are equally likely, independently across blocks: adjoining fixed sites impose no further constraints because both bounding profiles are admissible. Its mean number of ones is q/2. In particular the conditional expected sum of heights across the run is (Σ_j l_j+Σ_j u_j)/2 (not a sitewise mean). These facts reproduce the pinned-row identity of K057 §3.

Now use the bounded slab. For any two successive free sites in a run, if adjacent the previous inequality gives strict increase of l. If not adjacent, some intervening site k is fixed, so u_j≤u_k=l_k≤l_{j'} by monotonicity of both profiles. Again l_{j'}≥l_j+1. At a free site l_j≤m+K−1 and l_j≥m. Therefore the total number of free sites in **the entire run** is at most K, not merely an estimate for each free block. Whatever the configuration outside, the sum of heights in this run ranges through an interval of length at most K. Its conditional variance is ≤K²/4, by the elementary variance bound for a real random variable in an interval. Distinct runs are conditionally independent since no constraint couples them except through fixed endpoints or exterior rows. Thus

    v_i := E Var(S_i | all other rows) ≤ b_i K²/4.

If K=0, all heights deterministic and the conclusion immediate.

## 3. Pinned-row covariance maximum principle

For completeness, the following local monotonicity argument is independent of global domain shape. The outside function

    M_i = (S_{i−1}+S_{i+1})/2 − E[S_i | all other rows]

is increasing in the outside heights (any omitted deterministic terms due to centering are constants). Pair each raw lower bound at j+1 with raw upper at j against A_j+B_{j+1}. Their sum equals A_j+B_{j+1}. If both clipped bounds present, subtracting them changes the balance to

    −(c−max(A_j,B_{j+1}))_+ + (min(A_j,B_{j+1})−d)_+,

where c,d are fixed endpoint clipping constants; both summands are nondecreasing. If one or both bounds are absent, omit them from the sum, adding their clipped nondecreasing functions back. Each outside variable occurs exactly once in these pairs, and unpaired contributions have positive coefficient. For terms involving a missing neighbor, no valid bound uses that nonexistent pair, so only the present outside variables remain. Boundary height variables fixed and all centering constants do not affect monotonicity. This proves the balance identity even at irregular lattice boundaries. In particular it does not rely on a slab decomposition of a fixed polygon.

Fix a target row t and g_i=Cov(S_i,S_t). Association gives Cov(M_i,S_t)≥0 for all i. For i≠t, S_t is exterior measurable to row i, so Cov(E[S_i|outside i],S_t)=g_i. For i=t, the total variance identity gives Cov(E[S_t|outside t],S_t)=g_t−v_t. Therefore

    2g_i ≤ g_{i−1}+g_{i+1}+2 1_{i=t} v_t,      g_0=g_N=0.

The discrete interval Green function G_N(i,t)=min(i,t)(N−max(i,t))/N solves −ΔG=δ_t with zero endpoints. Apply the discrete maximum principle to g_i−2v_t G_N(i,t):

    Var(S_t)=g_t ≤ 2v_t t(N−t)/N ≤ (N/2) v_t ≤ C n b_t K².

This reuses the existing K057 pinned-row argument but replaces its long polygonal slab/interlacing cost proof by the deterministic bounded-height free-site count. It applies at every row, including vertex levels and arbitrarily varying microscopic boundary.

## 4. Area tests and topology

For real or complex weights w_j with |w_j|≤1, all height covariances nonnegative by association, so

    E | Σ_j w_j (H_{j,i}−E H_{j,i}) |² ≤ Var(S_i) ≤ C n b_i K².

Piecewise linear interpolation means any area test of sup norm ≤1 is a weighted sum of vertex heights, each coefficient bounded in absolute value by C n^-2 (each triangular hat basis has O(n^-2) area and only O(1) incident triangles). This is exact, including triangles meeting the boundary. By Minkowski in L² and Cauchy–Schwarz across rows,

    ||∫ ψ X_n||_2 ≤ C ||ψ||∞ n^-2 Σ_i K sqrt(n b_i)
                  ≤ C ||ψ||∞ K n^-2 sqrt(n) sqrt(N Σ_i b_i)
                  ≤ C ||ψ||∞ K sqrt(B_n)/n.

For any Fourier coefficient on a larger common flat torus, the sup norm of normalized Fourier test is bounded uniformly, so E|coefficient|²≤ C K² B_n/n². Multiply by (1+|k|²)^−s and sum over all integer k; finite for s>1, yielding convergence to zero in mean square in H^-s with that bound. Rotation/permutation of coordinates covers any of the three coordinate-plane facets. For Kenyon's microscopic height x+y+z=X+Y+3z, multiply the centered result by −3; the deterministic affine term cancels.

## 5. Why arbitrary O(1/n) wire approximants meet the hypotheses

The original wire is smooth compact in a coordinate plane and projects to a simple boundary of a bounded domain. The simple lattice wire admissible by source §1.2.1 has Hausdorff distance O(1/n) in physical coordinates. All microscopic z coordinates lie in a common interval of O(1) integer width K. Projection is linear, so every boundary vertex in projected coordinates lies within O(1/n) of the smooth limiting boundary. That fixed smooth curve has tubular neighborhood area O(r) for thickness r (finite length; cover by O(1/r) balls of radius 2r along arclength). The projected lattice has mesh comparable to 1/n and separated vertex points. Disjoint balls of radius c/n about each boundary vertex fit in a tube of thickness O(1/n) with area O(1/n). The simple projected boundary has no repeated vertices, since it bounds the monotone graph disk. Therefore B_n≤C n. Diameter O(n) also follows. The theorem applies to every such admissible approximation, irrespective of microscopic zigzags, jumps or layer constraints. If the approximation rate is not O(1/n), use the general K,B condition; no extension beyond that condition asserted.

## 6. Prior art and remaining source gap

The broad late-2026 field theorem of Jiaoyang Huang (arXiv:2609.04789) covers cyclic polygon directions, connected liquid and no forced interior data; the wholly frozen case and arbitrary smooth boundary approximants are not its theorem. Borot–Gorin–Guionnet (arXiv:2601.16377v2) treat off-critical glued domains with fixed and free filling fractions; with free fillings a discrete Gaussian offset can occur, but their hole example is outside the original disk wire scope. The present elementary theorem uses no such inputs and no new end-to-end Lean formalization. It is a new scoped extension of the prior K057 one-layer result; novelty against all literature not certified.

K057 remains restricted overall. The original source allows mixed liquid/frozen facets and approximating wires without a fixed Hausdorff rate, and asks for the fluctuation law, not just its centered vanishing on all-planar wires. For a partial facet in a mixed liquid domain, local conditional fluctuation control may show that a height differs little from its *conditional* average with exterior data fixed. But the exterior is random; the long-range offset can fluctuate, and the global zero row boundary covariance argument above cannot simply be applied on an interior cut with nonzero random boundary covariance. Nor does the bound identify a GFF in liquid components. Thus no unrestricted upgrade.
