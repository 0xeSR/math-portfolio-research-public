# K239 independent adversarial review

**Verdict: written PASS at exact logarithmic-average scope.** No decisive gap in the normalization, localized weighted meeting-count lemma, or logarithmic refinement. Pointwise area mass and length-area conjectures remain open.

## Source and law

Kassel, Kenyon and Wu, arXiv:1203.4858v1, pp.2–3, give the probability law of a uniform cycle-rooted spanning tree (connected spanning unicycle) on finite planar graphs. Their normalization is λ_G∼|V|κ_G/8 in square-grid exhaustions, citing Levine–Peres/Kenyon–Wilson, and asymptotic expected length 8. They conjecture a pointwise K^−2 area law and a length-area relation of order K^(5/8).

Deleting any prescribed edge e of a fixed simple positioned polygon C yields a bijection between unicycles with cycle exactly C and spanning trees containing C\e. Since the latter path connects the endpoints of e, those trees cannot also contain e. This bijection also shows that the probability of containing C\e is independent of which edge is prescribed, in finite boxes and then in the infinite UST. Write this probability w(C), constant on translation classes. For a fixed translation class, the number of interior placements divided by |V| tends to one in growing boxes, and local tree pattern probabilities converge uniformly when placement distance from the boundary tends to infinity. The uniformity follows by sandwiching with centered finite free tree laws and the infinite tree using the standard boundary-condition comparison for inclusion of fixed edges. The source normalization then gives P(C)=8w(C). Tightness of the shape law follows from the bounded mean perimeter (or the per-edge deletion law); no missing probability factor is introduced.

## Translation-difference identity

Complementing a primal unicycle gives a dual spanning forest with two components, one containing the exterior dual vertex. A fixed pair of dual faces 0,z is separated precisely when the finite enclosed area S contains one but not the other. The all-minors matrix-tree count of such separating forests divided by the tree count is the unit-conductance effective resistance R_eff(0,z) in the wired finite dual graph. The outer component need not be specified in the determinant count: it belongs to one of the two roots' components automatically.

For fixed 0,z, every separating polygon crosses a finite chosen dual path connecting them. At any corresponding primal edge, deletion gives mutually exclusive possible paths in the primal UST. Consequently the total mass of separating polygons leaving a ball of radius N is bounded by a finite sum of probabilities that neighboring endpoints are disconnected inside a fixed large local box. Free finite USTs converge locally to the connected planar infinite UST, and these local connectivity probabilities tend to one. This gives the needed tightness for passing the partition sum to the infinite lattice. Translation invariance counts each direction of separation equally (for shape S the number of placements covering 0 not z equals |S\(S−z)|; reverse is equal by symmetry of autocorrelation). Therefore
    D(z)=∑_C w(C)|S\(S−z)| = R_eff(0,z)/2.
The unit-conductance square-grid resistance is half the conventional simple-random-walk potential kernel, since the graph Laplacian is 4(I−P) and the resistance is twice the potential-kernel Green difference. Since a(z)=(2/π)log|z|+O(1), D(z)=(1/(2π))log|z|+O(1). This confirms the exact normalization.

## Tail per edge

For fixed e=xy, the events {C\e⊂UST} over all positioned simple polygons C containing e are disjoint: each prescribes the unique simple path from x to y. If diam(C)≥D, this path leaves a ball of radius cD about x (at least one of two diameter-realizing points is far from x). The probability is bounded above by the disconnection probability with fully wired boundary on that local ball: wiring stochastically decreases internal tree edges, hence decreases the increasing event that x,y connect internally.

Wilson's algorithm in that wired ball starts with radial LERW from x to the root, then independent SRW from y until it hits the first branch or exits. If it hits before exit, the two endpoints connect inside the ball. Lawler–Viklund, arXiv:1603.05203, Proposition 6.14 (printed p.65), gives the required O(D^−3/4) upper bound for SRW started at x escaping to the ball boundary before returning to the independent radial LERW. Conditioning on its first step averages the four neighboring-start events; each individual probability is at most four times this average. Thus
    ∑_{positioned C∋e, diam(C)≥D} w(C) ≤ C D^−3/4.
The domain and boundary constants can be absorbed by taking a fixed-factor smaller ball. This establishes the claimed per-edge bound with the exact primary reference.

## Localized meeting count

Let r large, D≥10r, λ≥1, L=r^(5/4)/λ≥1. Consider positioned simple polygons of diameter ≥D meeting the closed ball B(0,r). A cycle can be assigned an incident edge with an endpoint in B(0,r+1). Call good those with at least L edges whose endpoints both lie in B(0,3r), bad otherwise.

For good cycles, sum their weighted edge incidences over the O(r²) edges of B(0,3r) and divide by L:
    good mass ≤ C r² D^−3/4/L = C λ r^(3/4)D^−3/4.

For each bad cycle choose an edge e with endpoint x in B(0,r+1). Deleting e yields the simple UST path from x to the other endpoint. Since diam(C)≥10r this path reaches outside B(0,3r). Its initial segment to the first such exit uses at most L+1 edges, because all preceding edges lie wholly in that ball. Its Euclidean displacement from x is >r for r sufficiently large. Thus the event is contained in the intrinsic-ball failure {B_U(x,L+1) not contained in B_E(x,r)}. By Barlow–Croydon–Kumagai arXiv:1407.5162, Theorem 2.1(a), printed p.8, this has probability ≤C exp(−c λ^(2/3)) (replace λ by λ/2 to absorb +1). For each assigned e, events for distinct cycles are disjoint by the unique x-y path property, so there is no factor for how many cycles share e. Summing over O(r²) possible assigned edges gives
    bad mass ≤ C r² exp(−c λ^(2/3)).
This proves the asserted weighted meeting count. No independence, conditional LERW tail, or unproved area-perimeter asymptotic is used.

## Refined logarithmic asymptotic

For the lower bound choose r=floor(√K/(log K)^4), z=(r,0), λ=(log r)^2. Every positioned polygon covering 0 but not z crosses the straight dual path joining these faces and therefore meets B(0,r+O(1)). A polygon enclosing >K unit faces has diameter at least c√K (its bounding rectangle area ≤diam²). Hence its total contribution to D(z) is bounded by the meeting-count estimate with D=c√K and a fixed-factor larger r. The good term is O((log K)^2·(log K)^−3)=O(1/log K). The bad term is O(r² exp(−c(log r)^(4/3)))=o(1). The A≤K contribution is at most ∑_{C:A≤K} w(C) A. Consequently
    ∑_{k≤K} kP(A=k) ≥ 8D(z)−o(1)
        = (2/π)log K − O(loglog K).

For the upper bound choose R=ceil(√K log K), average D(z) over z in the square [−R,R]^2. For every finite S, summing |S∩(S−z)| over all z gives |S|². The restricted average of this overlap is therefore at most A²/(2R+1)^2. On A≤K, the average uncovered count is at least A(1−K/(2R+1)^2). Averaging the exact D identity and dividing by this factor gives
    ∑_{k≤K} kP(A=k) ≤ (2/π)log K+O(loglog K).
Indeed log R=(1/2)log K+loglog K+O(1), and multiplying the O(log K) bound by (1−O(log^−2 K))^−1 changes it by only O(1/log K).

Thus the precise statement is
    ∑_{k≤K} kP(A=k) = (2/π)log K+O(loglog K)
as K→∞. In particular the exact logarithmic Cesàro coefficient is 2/π. Dyadic shells improve the earlier elementary tail estimate: for K sufficiently large,
    P(2^jK≤A<2^(j+1)K) ≤ [S(2^(j+1)K)−S(2^jK−1)]/(2^jK)
        ≤ C(1+loglog(2^(j+1)K))/(2^jK).
Summing in j gives P(A≥K)=O((1+loglog K)/K). This is an unconditional quantitative improvement, not the pointwise conjecture.

The proof is sound at this scope; a logarithmic cumulative estimate cannot by itself imply individual masses asymptotic to (2/π)K^−2 or the proposed length-area law. No literature priority or full Lean theorem claimed.
