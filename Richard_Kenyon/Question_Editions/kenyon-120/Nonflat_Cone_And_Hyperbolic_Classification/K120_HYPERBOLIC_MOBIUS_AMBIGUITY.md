# K120: exact nonuniqueness of Euclidean aggregate-shape fate under hyperbolic uniformization

**Proposition.** Under the original paper's definitions taken together, the Euclidean similarity-shape fate of aggregate conformal tiles is not an invariant of a general combinatorial subdivision rule. Even a single fixed finite rule subdividing each square into a 2-by-2 array at every step can have a constant aggregate shape, two distinct alternating shapes, or continuum many similarity-cluster shapes, depending only on the allowed choices of disk uniformization at successive levels, without altering the rule or the combinatorial tiling at all.

This is a normalization obstruction for the literal generality of Question 3, not a universal classification after specifying a consistent normalization. It does not rely on pathological initial tilings, on modifying the local subdivision with time, or on assigning marked-corner changes to the shape definition.

## Exact original definitions

Kenyon–Stephenson, *Shape Convergence for Aggregate Tiles in Conformal Tilings*, arXiv:1703.04371v1, §3 pp.5–6: a combinatorial tiling is metrized with unit regular polygons and local power-map conformal charts. The uniformization may be C or D, and the resulting conformal tiling is uniquely determined only up to Möbius transformations of G. They note that the geometric substitution tilings to which their theorem applies are parabolic.

Section 5 p.7 defines shape convergence of plane Jordan domains by Hausdorff convergence under Euclidean similarities. Section 7 p.12, Q3 asks: “What is the limiting fate of aggregate conformal tiles for general combinatorial subdivision tilings?” These two definitions together present an issue outside the parabolic geometric class: automorphisms of D are generally not Euclidean similarities. We show the issue has real consequences in a fixed genuine refinement rule.

## 1. A hyperbolic affine square complex

Take the regular tessellation {4,5} of the hyperbolic plane: regular hyperbolic geodesic squares with five squares at every vertex. This exists by the hyperbolic triangle reflection construction using angles pi/2, pi/4, pi/5 (sum 19pi/20<pi); reflect the right triangle about its edges, and group eight triangles around the pi/4 center to give the square tessellation. At a square corner there are two incident pi/5 triangles, giving interior angle 2pi/5. Let K be the resulting combinatorial square complex, a locally finite cell decomposition of a topological plane with a single unoriented square type and degree five at every coarse vertex.

Metrize K with unit Euclidean squares glued isometrically along full edges. At a vertex the affine cone angle is 5pi/2, so the canonical complex power chart has exponent 4/5. Its canonical Riemann surface is conformally equivalent to D, with conformal tiles precisely the geodesic hyperbolic squares in the Poincaré disk.

Here is a direct proof of the equivalence. By the Riemann mapping theorem with Jordan-extension theorem, each open affine unit square has a conformal map to the interior of its corresponding regular hyperbolic square, taking corners in the cyclic order. To see the simultaneous four-corner matching, normalize a disk Riemann map of each square at its rotation center; each quarter-turn conjugates to a disk automorphism fixing 0, hence is a quarter-turn rotation (the cyclic direction follows from orientation). The four mapped boundary vertices are equally spaced around the disk, so one rotation matches the two sets of four ordered corners. By uniqueness of a conformal map mapping three specified distinct boundary vertices, it also intertwines all reflection symmetries, including those of adjacent squares. Across each edge, the maps on the two tiles glue by Euclidean reflection in the affine edge and hyperbolic reflection in the geodesic edge; Schwarz reflection extends them analytically. At any coarse vertex, the canonical power chart is a punctured-disk coordinate and the glued map is bounded near the missing point, continuous and injective there. The removable singularity theorem extends it holomorphically; injectivity makes its derivative nonzero in the chart. This gives a global conformal homeomorphism from the affine complex to the Poincaré disk.

## 2. True subdivision with unchanged global conformal structure

Choose a fixed integer k>=2, e.g. k=2. The sole subdivision rule replaces each square by its k-by-k combinatorial grid of k^2 square cells. Shared edges subdivide compatibly; there is one square type throughout (consistent base-edge orientation is immaterial for a rotationally invariant square-grid rule, or may be transported as a marking). All new fine vertices in the interior of a coarse square or edge have valence four. Original coarse vertices retain valence five.

On the unchanged underlying topological plane, realize the fine affine gluing metric by splitting each prior unit square into Euclidean subsquares of side 1/k, then multiplying lengths by k to make all fine squares unit-sided. This is exactly the canonical level-one affine complex with its unit regular polygons. In the old physical coordinates its metric is a global constant multiple of the old metric. Iteration multiplies lengths by k^n relative to the original affine metric, including at conical vertices. Thus all levels have the same canonical Riemann surface, and the conformal chart to D from §1 is valid at every level. In that fixed uniformization each n-aggregate of a root tile is literally the same closed hyperbolic geodesic square P. This is a genuine exponentially refining deterministic rule with in-situ conformal subdivision.

The allowed uniformizations of every level are also M_n composed with the fixed chart, for arbitrary M_n in Aut(D). Accordingly the n-aggregate has Euclidean point set M_n(P).

## 3. Two inequivalent shapes for the same rule

Use a disk isometry to center a root square P at 0. Its four geodesic side segments have supporting geodesics that do not pass through 0, since 0 is in its interior; in the Poincaré disk all are non-straight circular arcs on circles orthogonal to the unit circle. Thus the boundary of P contains no nontrivial straight segment.

Choose a nonvertex point a on the boundary of P that lies on one side (for instance the closest point of that side to 0). The automorphism

    M_a(z) = (z-a)/(1-conjugate(a) z)

sends a to 0. It takes the supporting hyperbolic geodesic of the chosen side to a disk diameter, so the boundary of M_a(P) contains a nontrivial straight segment. The other sides remain non-straight if their supporting geodesics do not contain a. In fact their supporting geodesics cannot all contain a: adjacent geodesic supports intersect the chosen supporting geodesic only at the distinct corners, not at a; regular square symmetry also excludes overlap with the opposite support.

No Euclidean similarity (including reflection) can transform a boundary without any line segment into one containing a line segment. Thus P and M_a(P) are distinct Jordan similarity classes, unrelated to any retained mark or label.

If M_n=id at every level, the aggregate sequence converges in shape to P. If M_n=id on even n and M_a on odd n, its exact two similarity classes alternate and there is no single shape limit. For clarity that conclusion follows from compactness of Euclidean similarity normalizations: if one fixed bounded nondegenerate compact set has similarity images tending in Hausdorff distance to another nondegenerate compact set, diameters imply the scaling factors tend to a finite positive number, translations are bounded, and rotations/reflections have a converging subsequence. The two sets must themselves be similar. Hence a common Jordan subsequential shape limit cannot identify these two inequivalent exact shapes.

## 4. Continuum cluster possibilities with no change of combinatorics

Let M_t=M_(t a) for t in [0,1]. The family M_t(P) is continuous in Hausdorff distance and every member is a genuine compact Jordan domain; denominators are bounded away from zero on the compact parameter-domain product. The absolute curvature of each of its four supporting geodesic arcs is a continuous function of t, extended by zero for a line. This follows directly from a fixed supporting geodesic represented as a generalized circle and the continuous disk Möbius action; the Euclidean curvature varies continuously including the degeneration from a circle orthogonal to the axis circle to a diameter. Equivalently use the three-point curvature expression 4*triangle-area/(product of distances); three pairwise distinct points of each original side have continuous distinct images under all M_t.

Define the unmarked similarity invariant C(P') as min(kappa_i)/max(kappa_i) over the four side curvatures; the corner angles 2pi/5 ensure the sides are identifiable from the boundary itself. The maximum is strictly positive for any t: a straight support must pass through 0 and distinct side supports can share at most one chosen point each; at least two adjacent supports cannot share an interior-side point, and no point of D lies on all four distinct supports (adjacent supports intersect in different corners). By regularity C(P)=1, while C(M_a(P))=0. Continuity and the intermediate-value theorem give all values in [0,1].

Choosing a sequence (t_n) dense with every tail dense in [0,1] yields the exact nondegenerate shape-cluster family {similarity class of M_t(P): 0<=t<=1}. Compactness of the family and uniform positive diameter give the converse inclusion. The curvature-ratio invariant takes every value in [0,1], so the family contains continuum many distinct unmarked Euclidean similarity classes. A sequence dense in any chosen compact parameter subset similarly realizes its image under the continuous shape map as the entire cluster set.

## Conclusion and boundary of claim

This proves a normalisation-dependence counterexample for the question's literal unrestricted setting; it cannot be repaired merely by finite types, finite local complexity, genuine exponential refinement, or keeping the entire conformal surface fixed. To pose an invariant general limiting-fate question one must either restrict to parabolic tilings (where uniformizations differ by Euclidean similarities) or specify a coherent disk normalization, or redefine shape modulo disk Möbius transformations. The example does not settle the resulting repaired question for arbitrary subdivision rules, and does not contradict the original paper's parabolic geometric theorem.

Written mathematical proof; no principal Lean formalization or novelty priority claim.
