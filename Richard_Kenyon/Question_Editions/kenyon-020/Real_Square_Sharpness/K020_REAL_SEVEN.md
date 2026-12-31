# K020: sharp upper coefficient remains sharp with arbitrary real square sizes

## Statement and exact source scope

The original K020 manuscript gives the sharp upper coefficient 41/(7 log₂ 7) for integral square tilings, using the 7×8 witness verified only under the integral convention. We show that even allowing arbitrary positive real side lengths, a 7×8 rectangle still needs at least seven squares. Thus the same sharp upper coefficient is valid and best possible in the larger real-size convention:

    N_real(p,q) ≤ q/p + [41/(7 log₂ 7)] log₂ p,

for positive integer sides p≤q, with equality at p=7, q=8 (the previously proved integral construction gives the upper bound). The corresponding strict-inequality coefficient interpretation is unchanged. The original source Kenyon, *Tiling a rectangle with the fewest squares*, arXiv:math/9411215v1, Theorem 1 and §9, uses integral squares for its upper construction and permits arbitrary real square sizes in its lower-bound assertion. This supplement strengthens the already resolved upper-constant clause to the more permissive real-size interpretation. It does **not** solve the optimal logarithmic lower coefficient or the planar spanning-tree extremum.

## 1. Electrical network translation

Suppose a 7-high by 8-wide rectangle were tiled by at most six squares with arbitrary positive real sides. The usual square-tiling electrical construction (Brooks–Smith–Stone–Tutte; as used in Kenyon) places vertices at connected horizontal boundary segments of the tiling and a unit resistor for each square between its top and bottom segments. Orient each resistor downward, assign potential equal to the segment's y coordinate, and current equal to the square's side length. Ohm's law holds; Kirchhoff holds at every interior segment because the total side lengths immediately above equal those below, both equal to the length of the segment. Top and bottom are single terminals, total voltage difference 7 and net current 8. Thus the effective resistance is 7/8. The graph is connected: in every component with edges, a vertex of maximal height cannot be an interior vertex by positive current conservation and no incoming edge at that component maximum; it must be the top terminal. Thus all edges belong to the same component (similarly every component reaches the bottom). It is loopless since each square has different positive top and bottom heights; parallel edges are allowed. If arbitrary rotations of squares are allowed, the shared positive-length edge contacts propagate the boundary orientation to every tile (cross a generic path between interiors avoiding vertices), as in the existing manuscript.

We prove that no finite connected loopless **multigraph**, without even requiring planarity, with at most six edges can have effective resistance 7/8 between two distinct vertices. This suffices for the real tiling obstruction. As usual let T be its spanning-tree count and F its two-component spanning-forest count separating the two marked terminals (edge copies distinguished). The matrix-tree theorem gives R=F/T. Thus T must be a positive multiple of 8 and F=7T/8.

## 2. Small vertex counts; exact four-vertex classification

Write n for the number of vertices, m≤6 for edges. A tree has T=1, so is excluded. Every non-tree connected graph satisfies n≤m≤6. With two vertices T=m≤6. With three vertices, the nonzero Laplacian eigenvalues sum to 2m and their product is 3T; AM–GM gives T≤m²/3≤12. Hence if T multiple eight then T=8. But a two-component spanning forest on three vertices has one edge, so F≤m≤6, not 7.

With four vertices, the same eigenvalue estimate gives T≤(2m/3)^3/4≤16. Label the terminals s,t and other vertices a,b. Let x be the multiplicity of st, y that of ab, A the total multiplicity of edges joining a to either terminal, and B the analogous number for b. Thus x+y+A+B=m. The two-root Laplacian minor on a,b gives

    F=(A+y)(B+y)−y²=AB+y(A+B).

In particular F≤(A+B+y)²/3≤12, by elementary AM–GM or squared differences, excluding T=16,F=14. It remains T=8,F=7.

- If x≥2 then T≥xF≥14: each of the x direct edge copies belongs to exactly F spanning trees (add it to a separating two-forest), and no tree can contain two parallel st edges.
- If x=1 then removing that edge leaves exactly T−F=1 spanning tree. A connected multigraph with unique spanning tree is a tree, so adding the removed edge makes the graph unicyclic on four vertices, which has at most four spanning trees. Contradiction.
- Therefore x=0, and AB+Ay+By=7 with A+B+y≤6. If one variable is zero, the product of the others must be 7, forcing their sum at least 8. If all three at least 2, the sum of pair products is at least 12. Thus the minimum is 1; with the remaining positive integers v,w, (v+1)(w+1)=8, forcing {v,w}={1,3}. Hence {A,B,y} as multiset is {1,1,3}.

If y=3 and A=B=1, each nonterminal attaches by one edge to a terminal; connectedness forces opposite terminals, and the network is a series of two bridges and a triple parallel edge, T=3. Otherwise y=1; swap a,b if necessary so A=3, B=1. The unique edge from b to a terminal attaches, say to s. Let p count a-s edges and q' count a-t edges, p+q'=3, q'≥1 by connectedness. Then t is joined to the rest solely by q' parallel edge choices, while the graph on {s,a,b} is a triangle with multiplicities p,1,1 and spanning-tree count 2p+1. Thus

    T=q'(2p+1),   (p,q')∈{(0,3),(1,2),(2,1)},

which yields 3,6,5, never 8. This exhausts all four-vertex cases without enumeration.

## 3. Five or more vertices; bicyclic cores

For n≥6, m≤6 and connected graph, either a tree or unicyclic; unicyclic T equals length of its sole cycle, at most six. Hence excluded.

For n=5 only m=6 (bicyclic) could matter, since unicyclic has T≤6. Prune tree branches and suppress maximal degree-two chains in the remaining core, recording positive path lengths. The minimum-degree-two connected core has cyclomatic number two, so Σ_v(deg(v)−2)=2. It therefore has either one degree-four vertex (two cycles meeting at that articulation) or two degree-three vertices (three paths between them, or a single joining path and a cycle at each end). This gives exactly the familiar theta or two-cycle cores, allowing length-two parallel-edge cycles because original looplessness forbids length-one cycles. Pruned trees and connecting bridges do not affect spanning-tree count.

- In the two-cycle case, with cycle lengths a,b≥2 and a+b≤6, T=ab≤9. For T=8 necessarily lengths 2 and 4. These already use all six edges, so the cycles must share one vertex, with no additional bridge or pendant edges. Within a cycle of length L, effective resistance between vertices at circular distance d is d(L−d)/L (parallel paths); resistances across the two blocks add through their common articulation. The possible positive resistances are 1/2, 3/4, 1, 5/4, and 3/2, none 7/8.
- In the theta case, with three paths of lengths a,b,c≥1 and a+b+c≤6, T=ab+ac+bc≤12 (a spanning tree deletes one edge in each of two distinct paths). Thus T=8. If all lengths≥2 the pair-product sum≥12; otherwise one length=1 and (b+1)(c+1)=9. Hence {a,b,c}={1,2,2}, core of five edges on four vertices, and the remaining edge for n=5,m=6 is a pendant bridge. Resistance between the pendant vertex and any other is ≥1, so cannot be 7/8. On the theta core itself the two branch vertices have resistance 1/(1+1/2+1/2)=1/2; the two middle vertices have resistance 1 by symmetry and two equal parallel length-two paths; a branch to a middle vertex has resistance 5/8 (eliminate the other middle vertex, giving branch-to-branch conductance 3/2, so the direct 1-ohm edge is in parallel with a 5/3-ohm path). Again none is 7/8.

All possible m≤6 networks are excluded. The established integral seven-square layout for 7×8 is a real-size layout, so seven is also its exact real-size minimum. Since the general integral upper theorem attains equality for this example, allowing real sizes cannot reduce its best universal upper coefficient.

## Verification and novelty limits

The above is an elementary written proof, not dependent on finite computation. Two independent finite network checks accompany it: exact integer determinant enumeration over all labeled multigraph edge multisets, and direct subset enumeration of spanning trees/two-root forests (not determinant). They verify every n≤6 cyclic possibility even without planarity. Finite arithmetic case checks in Lean support the classification but not the square-to-network geometry or general matrix-tree theorem. We have not located a prior explicit real 7×8 sharpness proof in the source manuscript; no priority over the wider recreational square-tiling literature is asserted without further search. Original lower coefficient remains partial, as it depends on the outstanding planar spanning-tree issue or an independent primitive-height bound.
