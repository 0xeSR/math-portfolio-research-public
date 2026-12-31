# K023: prefix conductance approximation for arbitrary multi-component square placements
**Partial result, internally independently reviewed at the stated scope.** This works without any assumption of rectangular, corner, or connected residuals, in the overall geometric-decay convention with a constant prefactor. It does not prove the stronger golden-ratio lower bound in this unrestricted convention, nor identify the exact optimum.

Let the original rectangle be x by 1, x in [1,2], and let a sequence of interior-disjoint axis-aligned squares of sides s_1,s_2,... have residual areas A_n=x-sum_{i<=n}s_i^2 satisfying
    A_n <= C lambda^n, C>0, 0<lambda<1.
Then for every n there exists a finite plane unit-conductance network with at most n edges whose effective conductance c_n between two distinguished nodes satisfies
    0 <= x-c_n <= A_n+8n^2 (sum_{i>n}s_i)^2.
In particular, if x is a badly approximable irrational, and S is the planar spanning-tree extremal edge rate of K021, then lambda>=S^(-2). Using the independently reviewed written K021 bound in this batch gives lambda >= (8/27) exp(3/250)=0.299873... . This lower bound remains weaker numerically than the golden factor 0.381966..., which is already proved for fixed-corner rectangular endpoints. Its new scope is arbitrary remaining shapes and arbitrary numbers of components, in the overall-prefactor convention (the stronger stepwise convention has the separate 0.7044... lower bound).

## Proof of finite-prefix approximation
The full sequence covers the outer rectangle up to null area because A_n tends to zero. Also s_{i+1}^2<=A_i, so the total sum of the square side lengths is finite. For Lebesgue-a.e. horizontal coordinate t, the vertical line x-coordinate t meets only finitely many square interiors: the projected horizontal intervals have summable lengths, so the first Borel-Cantelli lemma (or the union bound on the tail) applies. Exclude also the countable set of all vertical square-edge coordinates and the null set of t for which full coverage up to null area fails (Fubini). On each remaining vertical line the finitely many intervals from squares cover the vertical span up to null length. Consequently their endpoints meet exactly, with adjacent squares sharing the same horizontal boundary coordinate.

At every height, use connected components of the union of all horizontal square edges at that height as electrical nodes. Identify all top edges with the outer top boundary node and all bottom edges with the outer bottom boundary node. For each square put a unit-conductance edge from its bottom node to its top node, traversing the interior vertically. For the finite prefix keep its n edges and their nodes, together with the two boundary nodes even if isolated. This graph is a plane multigraph: each node is along a horizontal interval (the component may contain infinitely many square edges but is itself an interval); connect all finitely many incident edge endpoints by the segment between their extremes within that interval. Distinct such segments are disjoint (distinct heights, or distinct components at the same height). Their interiors do not meet a placed square's interior, since the full square-edge union is disjoint from interiors of *all* squares. Thus these intervals and the finitely many vertical edges give a plane drawing of a graph after contracting the node intervals. The outer boundary intervals can include parts of the outer boundary without crossing anything. No finite square edge is a loop because its height difference is positive.

Assign to each node its actual height p_v in [0,1], so a square edge carries current equal to its side s. At each interior node of the full graph, upward and downward incident side sums are equal: for almost every horizontal coordinate along the node's component, the matching finite vertical-line intervals described above meet at the horizontal boundary, and the two matching edges belong to the same horizontal component. Integrate over horizontal coordinate (countable incident edges, absolute summability). Top and bottom incident totals are x, by the same Fubini argument. Thus the full current divergences are zero on the interior and ±x on the outer boundaries. In the finite prefix, missing edges cause interior divergence b_v with
    sum_{v interior}|b_v| <= 2 sum_{i>n}s_i.
Indeed each missing square edge contributes its side length with opposite signs at its endpoints, whether or not either endpoint belongs to the finite graph.

Let L be the finite graph's Laplacian. With fixed boundary values 1 and 0, choose an energy-minimizing potential p_hat. On components meeting neither boundary choose the constant equal to the mean of p there. On components meeting a boundary choose the usual harmonic minimizer on other vertices. Write delta=p-p_hat, which is zero on both boundary vertices and mean-zero on every ungrounded component. For the energy E(q)=sum_edges(q_u-q_v)^2, harmonicity gives
    E(p)=E(p_hat)+E(delta),   E(delta)=sum_{v interior} delta_v b_v.
This follows by expanding the square and summing the cross term by parts. Effective conductance is exactly c_n=E(p_hat). Actual E(p)=sum_{i<=n}s_i^2=x-A_n.

For every non-isolated interior vertex in any connected component choose a path of length at most n to a boundary vertex of that component if grounded, or to a vertex with delta of opposite weak sign if ungrounded (exists by mean-zero). Then |delta_v|^2<=n E(delta) by Cauchy-Schwarz along the path. Isolated vertices have delta zero by the chosen convention. There are at most 2n non-isolated vertices, so
    ||delta||_2^2 <= 2n^2 E(delta).
Cauchy-Schwarz in the preceding energy identity now gives
    E(delta)<=2n^2 ||b||_2^2 <= 8n^2 (sum_{i>n}s_i)^2,
including the case E(delta)=0. This proves the approximation.

## Diophantine lower bound
The geometric tail bound gives
    sum_{i>n}s_i <= sqrt(C) lambda^(n/2)/(1-sqrt(lambda)),
so x-c_n<=C' (n+1)^2 lambda^n, with C' depending on C and lambda. For large n, c_n>0, hence the finite graph has a connected component containing both boundary nodes. Discard other components; they do not affect conductance. If this component has m<=n edges, its conductance is T/F, where T is its spanning-tree count and F the two-terminal separating spanning-two-forest count. The denominator after reduction q_n<=F<=m T<=n S^n, using the elementary resistance bound F/T<=m from the unit flow along a simple path and the definition of S.

For example x=sqrt(2) is badly approximable: for c_n=p_n/q_n within [0,2], |sqrt(2)-p_n/q_n|=|2q_n^2-p_n^2|/[q_n^2(sqrt(2)+p_n/q_n)] >=1/(4q_n^2). The numerator is a nonzero integer. Consequently
    1/[4 n^2 S^(2n)] <= x-c_n <= C'(n+1)^2 lambda^n.
Taking nth roots and sending n to infinity gives lambda>=S^(-2), as claimed.

No novelty priority asserted. Only a written auxiliary result, no end-to-end Lean verification. The full conjectural golden lower bound for arbitrary nonrectangular residuals, and the exact optimum of Kenyon's successive algorithms, remain open here.

## Conditional counting route to the golden bound
The finite-prefix estimate also gives an interval-covering reduction for a uniform algorithm over x in [1,2]. Let N(n) count distinct effective conductance values in [0,2] attainable by planar cofacial-terminal unit networks with at most n edges. Every input lies for large n in an interval [c,c+C'(n+1)^2 lambda^n] beginning at one of those conductances, since C and lambda are shared. Thus 1<=N(n) C'(n+1)^2 lambda^n and
    lambda >= 1/liminf_{n->infinity} N(n)^(1/n).
A universal bound N(n)<=poly(n) (phi^2)^n would therefore prove the conjectural golden bound for arbitrary successive placements, without rectangular residual hypotheses. However, the conventional Fibonacci bound on resistance denominators pertains to series/parallel networks and cannot simply be transferred to all planar networks: the K020 primitive grid construction in this same batch gives planar primitive heights at asymptotic rate exp(2 Catalan/pi)>phi. A bound on the *number of distinct rational values* might still hold even with unusually large denominators; no such general estimate has been proved here. See the primary Khan article on series/parallel cardinalities (arXiv:1004.3346), which discusses Farey bounds but does not supply a verified all-planar count.
