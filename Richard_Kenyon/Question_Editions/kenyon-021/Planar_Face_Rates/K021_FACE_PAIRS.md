# K021: sharpen the 4-regular planar bound using face-pair cycles

## Theorem and scope
For every sequence of finite **simple 3-connected 4-regular plane graphs** with n→∞ vertices and m=2n edges,

    limsup (log τ(G))/m ≤ (log(27/8))/2 − 11/729,
    limsup τ(G)^(1/m) ≤ sqrt(27/8) exp(−11/729) = 1.8096... .

This strengthens the 1.8145 bound of Majchrzak, *Spanning Trees per Edge: A Sharp Bound and a Question of Kenyon*, aiXiv:2612.03296 v2.4 (December 2026), §11 Proposition 22, on the indicated smaller class. It is not the square-grid constant 1.7916..., nor a general planar result. The method follows the prior Ihara–Bass cycle-count technique with an additional family of face-pair cycles. No novelty priority is asserted without further search.

## Proof
Let A be the ordinary adjacency matrix, L=4I−A the Laplacian and B the oriented-edge nonbacktracking matrix. Ihara–Bass yields, for 0<u<1/3,

 det(I−uB) = (1−u²)^n det(I−uA+3u²I).

The eigenvalues of the matrix on the right are a+uλ_i(L), where a=(1−u)(1−3u)>0. Kirchhoff's theorem implies det(I−uA+3u²I) ≥ a u^(n−1)nτ(G). Since every row sum of B is 3, log det(I−uB)=−Σ_(k≥1) tr(B^k)u^k/k. Thus

 log τ(G) ≤ −n log(1−u²)−(n−1)log u−log(an)−Σ tr(B^k)u^k/k.    (1)

Take u=(1−1/n)/3. The first three terms divided by n tend to log(27/8), uniformly over such G. Every face boundary is a simple cycle; for a simple 3-connected spherical embedding, distinct incident faces intersect in exactly their shared edge (the standard polyhedral embedding property). In particular each edge between two quadrilateral faces gives a simple 6-cycle, their union boundary. All these edge-associated cycles are distinct from each other and from face cycles: on either fixed side of a boundary, the enclosed face set is determined, and switching sides would imply the graph has only 3 or 4 total faces. But a simple 4regular graph has n≥5 and Euler gives f=n+2≥7. Each simple cycle of length k contributes 2k to tr B^k from its two orientations and k starting positions, distinct from those of other cycles of length k. Hence if q is the number of edges between two quad faces, the sum in (1) is at least

 2 Σ_faces u^length(f) + 2q u^6.                                      (2)

Let p=n3/n be the number of triangular faces divided by n. Euler and degree counting give f=n+2 and Σ length=4n. All lengths≥3; for integer l≥4, convexity of 3^(−l) gives

 3^(−l) ≥ 1/81 −(l−4)(2/243).

For l=3 the right side is 1/81+2/243, whereas actual value 1/27 exceeds it by 4/243. Summing, using Σ(l−4)=−8, gives

 Σ_faces 3^(−l) ≥ (n+2)/81 +16/243 +4n3/243.

Also |u^l−3^(−l)|≤(l/n)3^(−l)≤1/n by Bernoulli; across all faces this costs O(1). Consequently the first term in (2), divided by n, is ≥2/81 +8p/243−o(1).

Euler gives Σ_(l≥5)(l−4)n_l=n3−8, thus n4≥n+10−2n3. At least 4n4−m edges have quad faces on both sides (the number of quad incidences is 4n4, and every edge contributes at most one unless it is such an edge). Therefore q/n≥max(0,2−8p), and the second term in (2) divided by n is at least max(0,4−16p)/729−o(1).

Combining,

 (log τ(G))/n ≤ log(27/8) − [18+24p+max(0,4−16p)]/729 + o(1).

The bracket is ≥22 for p≥0: when p≤1/4 it is 22+8p, when p≥1/4 it is ≥24. Divide by two (m=2n), giving the theorem. Every error here is uniform in the face profile; even without any bounded facial length hypothesis this conclusion holds.

## Further scope and obstacles
The bound is robust for 3-connected 4-regular graphs with any large face degrees or many triangles, but the square-grid gap remains. As an additional conditional theorem, if liminf p≥2/3 the deficit is already sufficient: applying the discrete convex tangent at l=6 to all nontriangular faces yields Σ 3^(−l)/n ≥ p/27 +(1−p)/729 +(2−3p)*2/2187−o(1); the right side is increasing in p. Twice its value at 2/3 is 4/81+2/2187=0.050297... > log(27/8)−4 Catalan/π≈0.050152, proving the square-grid bound for this very triangle-rich subclass. This is much weaker than a global result. The remaining contribution to the full square-grid deficit comes from non-simple nonbacktracking cycles and larger face clusters; naive independent face-cycle bounds cannot certify it. General planar degree and connectivity reduction remains unresolved.

The strict triangular-subclass comparison is independently certified in `verify_K021_triangle_rich.py` with rational alternating-series bounds for Catalan and Machin's π formula and a positive-series geometric tail bound for log(27/8). Certified margin >0.0001295.

Independent internal written check: the Ihara–Bass determinant relation, polyhedral two-face boundary simplicity and distinctness, Euler deficit bound, and convex discrete tangents at 4 and 6 all rederived. The separate rational checker was replayed. No claim that this closes the planar supremum or all degree classes. AI-assisted supplementary written result.
