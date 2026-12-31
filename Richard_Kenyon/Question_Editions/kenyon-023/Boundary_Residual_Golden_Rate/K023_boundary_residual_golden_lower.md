# K023: the golden area-decay barrier for arbitrary boundary-attached residual regions

**Source and advance.** Kenyon, *Tiling a rectangle with the fewest squares*, [arXiv:math/9411215v1](https://arxiv.org/pdf/math/9411215v1), Theorem 2 and §4 remark, asks how far one can improve its shrinking-corner algorithm and suggests the golden squared factor (3−√5)/2. Previous portfolio proof `Fixed_Corner_Rates/K023_GOLDEN_CORNER_LOWER.md` established this lower bound for arbitrary finite layouts between rectangular residual endpoints. Here the residual need not be a rectangle, or even connected. At a subsequence of square counts, it suffices that every open residual component has closure meeting either the top or bottom boundary, a natural generalization of fixed-corner algorithms. More generally, it suffices that all later squares lie in two boundary strips whose depth is O(lambda^(n/2)) at those counts. The proof uses the earlier path-shunt conductance bound but a new argument for arbitrary numbers of residual components and terminals. The uniform optimal rate over all inputs and wholly arbitrary disconnected interior residuals remain unresolved.

## Exact statement

Take a rectangle (0,x)×(0,1) with x>0 irrational and any infinite sequence of positive axis-aligned squares with disjoint interiors contained in its closure. Let their sides be s_j>0, remaining area after n placements A_n=x−sum_{j≤n}s_j². Suppose for some fixed constants C>0 and 0<lambda<1,

    A_n≤C lambda^n  for all n≥0.

At each n define the open residual R_n by removing the first n closed squares from the open original rectangle. Suppose for an unbounded sequence of n, every component of R_n has closure intersecting the outer horizontal top or bottom edge. This includes any connected residual whose closure touches a designated corner. No restriction on intermediate placement order, topology, shape, number of components, or bounded aspect is imposed. Then with phi=(1+sqrt(5))/2,

    lambda ≥ phi^(-2) = (3−sqrt(5))/2.

The same conclusion holds if, instead of component attachment, for an unbounded sequence of n every square j>n lies in the union of two horizontal boundary strips of thickness delta_n≤C' lambda^(n/2). More quantitatively, if at a prefix n all later squares lie in the two strips of thickness delta<1/4, and the total sum of later side lengths S_n is finite, then

    2 S_n + n delta ≥ (1−2delta) phi^(−n).                 (1)

Assume here the whole sequence covers the rectangle up to null area and is countably infinite, with finite sum of sides; exponential area decay supplies both hypotheses.

## 1. Residual projections and geometry

Since s_(j+1)²≤A_j, the assumed decay gives summability of sides and

    S_n=sum_{j>n} s_j ≤ sqrt(C) lambda^(n/2)/(1−sqrt(lambda)).       (2)

Every component U of R_n is open and connected, so its vertical projection is an open interval. Almost every height in that interval has positive horizontal intersection length with U; by Fubini and full coverage by the square sequence up to null area, almost every such height belongs to at least one later square's vertical projection. Thus the projection's length is at most S_n. If the closure of U meets the top or bottom boundary, its projection approaches the corresponding endpoint 1 or 0; hence U lies in the boundary strip of depth S_n there. When S_n<1/4 these strips are disjoint. Every later square's interior is contained in R_n (intersection of its open interior with an earlier closed square would imply an interior overlap), so its bottom and top heights lie in one strip. Thus the component-attachment formulation reduces to (1) with delta=S_n.

## 2. Full countable electrical network and directed paths

Use the horizontal-segment graph from the original square-tiling correspondence and the prior K023 arbitrary-prefix proof. Nodes consist of connected components of all horizontal square edges at a given height; outer top and outer bottom are the distinguished nodes A and B. Each square is an edge from its bottom to top node, of conductance 1. The actual y-coordinate p_v is its potential; orient each edge downwards and give it positive flow equal to its side length. The total edge flow is finite by hypothesis.

Kirchhoff's law at every interior node holds even with infinitely many edges. To see this without tacit finite-degree assumptions: for almost every horizontal coordinate a vertical line crosses finitely many square interiors, because the sum of square horizontal side supports is finite; exclude also the countable collection of square vertical-edge coordinates and the null set where Fubini fails. The intervals from those finitely many squares cover the vertical span up to null length, so adjacent intervals meet at equal heights and their horizontal shared point lies in one node. Integrate this equality across the horizontal interval representing each node; incident horizontal edges on either side have disjoint interiors in the horizontal-coordinate sense, and absolute convergence follows from the total side-length bound. At top/bottom the net flows are x and −x respectively. A component of horizontal square edges may be nonclosed; endpoints have measure zero and do not affect the integral.

Every positive-flow edge lies on a finite directed A-to-B path. For the downstream assertion, let u be the bottom endpoint of the edge and R consist of all nodes reachable by finite downward paths starting at u, including u. If B were not in R, neither A nor B would belong to R (heights strictly decrease). No positive edge can leave R, by reachability. The chosen edge enters R, because its top endpoint has larger height than u. Summing zero divergence over the countable set R contradicts its strictly positive total incoming flow; the interchange of sums and cancellation of internal edges are valid by absolute summability of edge flows. Thus B is reachable. The upstream statement follows similarly by reversing flow and treating A as sink. Neither claim assumes the network is locally finite or lacks accumulation heights.

## 3. Prefix network, terminal groups, and a positive cross conductance

Keep only the first n square edges, their nodes, and A and B. Partition its vertices of potential at least 1−delta into high terminals U together with A, and of potential at most delta into low terminals V together with B. The sets U,V exclude A,B respectively. All omitted edges lie wholly in one strip, so no omitted edge is incident to a nonterminal. Choose the finite Dirichlet response on these terminals, eliminating all other vertices. Components without terminals may be discarded. The resulting response is represented by nonnegative symmetric conductances c_{uv} between distinct terminals, since off-diagonal currents are nonpositive when only one terminal has value one and all others zero. The sum of conductances from a terminal a is its minimizing unit-boundary energy and is at most the energy of the trial potential one at a and zero elsewhere, i.e. the degree of a in the prefix graph. In particular

    sum_{u∈U} c_{uA} ≤ n,     sum_{v∈V} c_{vB} ≤ n.            (3)

The actual potential is harmonic at every eliminated vertex (no omitted incident edge there). Its terminal currents b_u are therefore exactly these reduced currents. For each interior terminal its full-network divergence is zero; deleting later edges changes the divergence by at most their incident flows. Consequently

    sum_{u∈U∪V}|b_u| ≤ 2 S_n.                                  (4)

At least one cross-strip response conductance connects an interior terminal to the opposite group (possibly its outer boundary node). Indeed pick any later square, which exists at every n for this infinite sequence. If in the high strip, its lower node has potential <1 and at least 1−delta. Continue along the fully descending finite path to B established above. Along this path the last high-strip node is not A; the first low-strip node exists by arrival at B. The subpath between them avoids all other terminal heights and all its edges belong to the prefix, since every omitted edge is within one strip. Both endpoints therefore belong to the prefix network as terminals. This path implies c_{uv}>0 for its initial high interior u and final low v (possibly B), by the positive harmonic response into u with v at one and all other terminals zero. If the selected square is in the low strip, reverse the path argument toward A to obtain a positive c_{vu} with v interior low and u high (possibly A). Strict descending/upward orientation prevents visiting the other boundary terminal in the forbidden way. This reasoning permits arbitrarily many terminals and disconnected prefix components.

## 4. Existing path-shunt lower bound remains valid with arbitrary terminals

For any n-edge unit network and a pair of terminals u,v connected by a path avoiding all other terminals, the positive Dirichlet conductance c_{uv} is at least phi^(−n). Reproduce the prior K023 argument in the many-terminal setting.

Ground all terminals but v, whose value is one. Choose a shortest u-to-v path p_0=u,...,p_k=v avoiding other terminals. There is no nonconsecutive path chord (it would shorten the path), and the parallel multiplicity of each step is m_i≥1. Put every vertex outside the path at zero to get a comparison chain; the actual path potential dominates the comparison potential by the finite discrete maximum principle, since actual discarded values are nonnegative. Thus actual current entering u is at least the chain's incoming current I_0. Let s_i count unit edges from internal p_i to off-path vertices. These edge sets are disjoint and k+sum s_i≤n. Along the chain,

    u_i=u_(i−1)+I_(i−1)/m_i,
    I_i=I_(i−1)+s_i u_i  (except no shunt update at the last terminal).

Start (u_0,I_0)=(0,I_0), end u_k=1. Each horizontal shear with parameter 1/m_i≤1 has Euclidean operator norm ≤phi; each vertical integer shear is a power of unit shear and norm ≤phi^{s_i}. (The unit shear norm is phi, and the [0,1] bound follows entrywise using absolute vectors.) Therefore 1≤phi^{k+sum s_i}I_0≤phi^n I_0. This proves c_{uv}≥phi^(−n), including a single path edge. Other grounded terminals cause no difficulty.

## 5. Sum reduced currents of the strip with an interior cross terminal

Suppose the cross conductance has initial high interior terminal u∈U and opposite v∈V∪{B}; the low-interior alternative is identical after p→1−p. Internal terms with both endpoints in U cancel in the sum of reduced currents. Since every high-to-low potential difference is ≥1−2delta and every high-interior potential differs from A by at most delta, (3) gives

    sum_{a∈U} b_a
        = sum_{a∈U, b∈V∪{B}} c_{ab}(p_a−p_b)
          + sum_{a∈U} c_{aA}(p_a−1)
        ≥ (1−2delta) c_{uv} − n delta
        ≥ (1−2delta) phi^(−n) − n delta.

Use (4) to obtain (1). In the component-attachment formulation delta=S_n and at all sufficiently large selected n we have

    S_n ≥ phi^(−n)/(2(n+2)).

The geometric localization formulation directly gives 2 S_n+n delta_n=O((n+2)lambda^(n/2)), while (2) gives the same in the component-attachment case. Taking n-th roots along the unbounded sequence yields phi^(−1)≤sqrt(lambda), proving the theorem.

## Sharpness, scope, and verification

The golden rectangle has a greedy square sequence with exactly this area decay and a rectangular corner residual at every step, so no stronger lower factor can hold for individual irrational inputs in the theorem's class; the least uniform factor for *all* input ratios is not established. The source's explicit lower-bound conjecture is proved here for arbitrary boundary-attached residual algorithms, including arbitrary connected residuals touching a fixed corner, and for boundary-localized tails at the matching geometric rate. The source itself does not define a universal class for "similar algorithms"; arbitrary interior residual islands without the stated localization can have simultaneous inward/outward reduced currents that cancel, so (1) is not claimed there. No end-to-end Lean verification or external novelty priority is asserted.
