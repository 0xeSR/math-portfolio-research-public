# K021: quantitative square-grid bound for near-flat 4-regular plane graphs

## Statement and limitations

Kenyon's §9 in *Tiling a rectangle with the fewest squares* ([arXiv:math/9411215v1](https://arxiv.org/pdf/math/9411215v1#page=19)) asks the maximum spanning-tree count per edge for planar graphs, and notes the observed largest square-grid rate exp(2G/π). The unrestricted planar maximum remains open here. We give a quantitative partial structural reduction in the 4-regular plane class: any sequence beating the square-grid rate by a fixed positive amount must have a positive density of facial defects, not merely global topology differences or sparse departures from locally square structure. This uses standard return-probability tree entropy methods (Lyons and related literature); no priority claim for these methods.

**Theorem.** Let G be a finite connected loopless 4-regular plane multigraph, with n vertices and m=2n edges. Distinguish individual edges in random walks (parallel edges count separately). Let δ be the fraction of vertices incident to a face whose boundary is not a simple 4-cycle. For each integer R≥1,

    (log τ(G))/m ≤ 2G_Cat/π + 1/(4R)
       + 1/4 min{1,(2·3^(2R−1)−1)δ}
       + H_(2R−1)/(2n),                                  (1)

where H_k=Σ_(j=1)^k1/j. In particular for any sequence n→∞ with δ→0, the limsup of τ(G)^(1/m) is at most exp(2G_Cat/π). The conclusion includes locally cylindrical quotients or global identifications; no local injectivity radius assumption is needed.

## 1. Injecting bounded closed grid walks

Call a root vertex good to radius K if every vertex in its graph ball of radius K is incident only to faces bounded by simple quadrilaterals. The number of roots that fail this condition is at most δn(2·3^K−1), by symmetry of the distance relation and the ordinary degree-four ball bound 1+4Σ_(i=0)^(K−1)3^i=2·3^K−1.

At a good root, label the four incident directed edge germs by E,N,W,S in cyclic order. Transport that ordered directional frame across an edge by labeling its reverse as the opposite direction and assigning all other germs in the preserved cyclic order. This determines the next frame uniquely, even if some distinct edges share endpoints. Consequently a word in E,N,W,S of length≤K is realized as an edge walk starting at root with a transported frame, staying within the ball.

The following relations on words preserve the realized endpoint and final frame when they occur at intermediate vertices along such bounded-length walks. Inverse-direction cancellation is immediate: walking along one edge then its reverse restores the frame. Two consecutive perpendicular directions can be swapped: the corresponding two germs at the starting corner belong to a common incident face, which is a simple quadrilateral; following the two boundary routes around that face arrives at the opposite vertex. The transported frames there agree because the full quadrilateral traversal consists of four equal quarter-turns (cyclic labels), so total frame rotation is a full turn. Equivalently, label the four germs at the four vertices by following the ordered orientation of the four edges of the face, and note that both routes induce the same labels at the last vertex.

Every closed grid walk has direction word with equal counts E/W and N/S. By swapping neighboring perpendicular directions we can move all horizontal letters before all vertical ones; these swaps are precisely the quadrilateral relations, and intermediate words have unchanged length≤K. Then cancel adjacent inverse horizontal letters and vertical letters until nothing remains. Therefore its realized walk returns to the root (and its transported frame). Distinct grid direction words induce distinct walks in the multigraph because at the first differing letter their transported frames coincide but chosen edge germs are distinct. Thus at every good root the length-k return probability, for k≤K, is at least p_k^square, the corresponding simple random-walk return probability on the infinite square lattice (there are exactly four edge choices at every step).

## 2. Truncated spectral log and explicit error

Let P be the symmetric normalized adjacency matrix of G (each edge chosen with probability 1/4), with eigenvalues 1=λ_1, λ_2,…,λ_n in [−1,1). The matrix-tree theorem gives

    log τ(G)= (n−1)log4 −log n +Σ_(i≥2) log(1−λ_i).

For an odd positive integer K, the scalar bound log(1−z) ≤ −Σ_(k=1)^K z^k/k holds for every −1≤z<1: for z≥0 all omitted terms are nonnegative before the minus sign, and for z<0 this is the odd alternating-series upper bound. It includes z=−1 by convergence. Hence

    (log τ(G))/n ≤ log4 − Σ_(k=1)^K tr(P^k)/(nk) + H_K/n.

Trace(P^k)/n is average return probability and is nonnegative even for odd k. From the good-root walk injection, for k≤K it is ≥(1−Δ)p_k^square, with Δ=min{1,(2·3^K−1)δ}. Therefore

    (log τ)/n ≤ log4 − Σ_(k=1)^K p_k^square/k
                            + Δ Σ_(k=1)^K p_k^square/k + H_K/n.

Odd return probabilities on the square lattice vanish and

    p_(2j)^square = [binom(2j,j)/4^j]^2 ≤ 1/(j+1).

The formula follows, for example, from changing coordinates to x+y,x−y: one square-grid step corresponds bijectively to two simultaneous independent ±1 choices, hence closure means both one-dimensional walks return. The inequality holds by induction from j=0: the central-binomial normalized factor multiplies by (2j+1)/(2j+2), and (2j+1)²(j+2)≤4(j+1)³. Consequently Σ_(j≥1)p_(2j)/(2j)≤1/2, and its tail from j=R is at most 1/(2R), by telescoping 1/[2j(j+1)].

The classical square-lattice tree entropy is h_square=log4−Σ_(j≥1)p_(2j)/(2j)=4G_Cat/π; see, e.g., Lyons–Peres *Probability on Trees and Networks* and the square-grid count noted in Kenyon §9. Substitute K=2R−1 into the last bound and divide by 2 because m=2n. This proves (1).

For fixed R, let δ→0,n→∞, then R→∞, proving the near-flat asymptotic. Conversely a positive fixed excess ε over square-grid log-rate per edge forces δ bounded positively by (1) upon choosing R so that the tail <ε/2. This quantitative near-flat upper bound does not control families with extensive nonquadrilateral facial defects or arbitrary non-4-regular planar graphs, so it does not solve the original conjecture.
