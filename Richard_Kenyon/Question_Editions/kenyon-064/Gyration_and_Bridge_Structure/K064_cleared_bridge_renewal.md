# K064: exact renewal factorization of cleared planar polymer bridges

**Scope:** a new probabilistic structural theorem, not a complete expected-diameter exponent. It derives an infinite-mean renewal law directly from the exact planar total-volume formula and a logarithmic expected count of spatial renewal vertices.

Use unit contact length and orient the horizontal coordinate x. All labeled trees are given their normalized angle-product measure (one uniform absolute angle per edge); total volume on n labels is (n−1)!, by Kenyon–Winkler. Almost surely all x coordinates are distinct: for any pair, their difference is a nonconstant analytic function of rotations along their path; equivalently a fixed shape has only finitely many global orientations making their projections coincide. A bridge means the same polymer with its extreme x vertices designated as left and right endpoints. For n>=2, specify two distinct labels to be these endpoints, in that order. Their normalized angle volume is exactly (n−1)!/[n(n−1)] by symmetry. Divide by (n−2)! to obtain the bridge coefficient b_n=1/n.

Fix delta=sqrt(3)/2. A *cleared bridge* is a bridge whose endpoint x coordinates are each distance at least delta from all other x coordinates. Let c_n be its normalized volume divided by (n−2)!, with endpoints fixed labels. An internal *renewal vertex* v of any bridge is a vertex for which all others have |x_u−x_v|>=delta and for which there are vertices on both sides. Boundary equalities are negligible in angular measure.

**Theorem.** Let c(z)=sum_{n>=2} c_n z^{n−1}, and let q(z)=sum_{n>=2} q_n z^{n−1} count cleared bridges with no internal renewal vertex, in the same normalization. Then:
1. 1/[36(n−2)] <= c_n <= 1/n for n>=4.
2. c(z)=q(z)/(1−q(z)) as formal power series; q(1)=1 and sum_{n>=2}(n−1)q_n=infinity.
3. Uniformly sampled ordinary planar polymers have at most 2 H_n expected internal renewal vertices, where H_n=sum_{j=1}^n 1/j.
4. For cleared bridges, the expected number K of irreducible blocks is at most 1+72 H_{n+1} for n>=4. Their bridge series has logarithmic divergence, and
       1−q(z) = Theta(1/log(1/(1−z)))  as z increases to 1.

## 1. Endpoint extension and exact bridge volumes

The upper bound c_n<=b_n is immediate. To obtain a lower bound add two new labeled endpoint disks to any bridge on m=n−2 labels. Attach a new vertex at the left by a unit edge pointing inside ±pi/6 of the negative horizontal direction; attach another at the right with direction in ±pi/6 of the positive horizontal direction. Both choices have normalized angular measure 1/6. Each new vertex lies at least delta farther horizontally than the old endpoint, giving clearance.

To check no overlap, consider an old vertex other than the old left endpoint and translate the endpoint to 0. Its position v has x_v>=0 and |v|>=1 because the old endpoint is the minimum x endpoint. The new edge direction e=(-cos theta,sin theta) points outward left, with |theta|<=pi/6. Hence e·v<=|v|/2. Thus |e−v|²=1+|v|²−2 e·v>=1+|v|²−|v|>=1; the strict version holds off the boundary. The right endpoint follows by reflection. The two new vertices are at horizontal separation at least 2 delta>1. Their labels are fixed as new extrema; their old attachment vertices are recoverable as their unique tree neighbors, so the construction is injective in angle coordinates. This counts all m(m−1) choices of old extreme labels, each of volume (m−2)!/m; equivalently all ordinary polymers on the m old labels with total volume (m−1)!. Multiplying by 1/36 and dividing by m! gives c_{m+2}>=1/(36m).

## 2. Factorization through spatial renewals

At a renewal vertex v, no edge can join a vertex strictly to its left directly to one strictly to its right: such vertices have x coordinate difference >=2 delta>1. All left and right components must therefore connect through v. On a given side, every edge at v has x projection in absolute value >=delta and unit length, so its ray belongs to a cone of half-angle pi/6. Two such rays on the same side would subtend angle at most pi/3 and the two neighbors would be at distance <=1. Strict nonedge separation forbids this. Thus v has precisely one edge to each side, and deleting v disconnects the tree into exactly two pieces. Both pieces, with v retained as their common endpoint, inherit clearance there.

Conversely concatenate two cleared bridges at a common endpoint, translating but not rotating either. All other vertices in the left piece have x<=x_v−delta and all others in the right piece x>=x_v+delta, so they cannot overlap. The endpoint v is a renewal vertex, the resulting tree is a cleared bridge, and its internal renewals are exactly v and the renewals of the two pieces. Indeed the opposite piece can have no effect on clearance at an internal vertex of the given piece, being horizontally separated by at least 2 delta. Thus recursively cutting at every renewal vertex gives a unique ordered sequence of irreducible cleared bridges, and concatenation is the exact inverse.

If block sizes are n_1,...,n_k, their total size is n=1+sum_l(n_l−1). Fix the two external labels, assign ordered labels to the k−1 shared endpoints, and partition the remaining internal labels among the blocks. The number of choices is (n−2)!/product_l(n_l−2)!. Angular coordinates of blocks are absolute edge directions, so the concatenation map is a measure-preserving product map on the already separated regions; it introduces no overall rotation factor. Dividing by (n−2)! leaves the product of normalized irreducible coefficients. Summing over all k>=1 gives c=q+q²+...=q/(1−q). All statements are coefficientwise and require no complex analytic convergence.

For 0<=z<1, upper/lower coefficient bounds imply c(z) is finite and comparable to log(1/(1−z)) as z→1. By nonnegativity, q(z)=c(z)/(1+c(z)); hence q(1)=1 by monotone convergence, and 1−q(z)=1/(1+c(z)) has the claimed logarithmic behavior. The coefficients q_n thus define a probability law for block edge count N=n−1. If this law had finite mean, 1−q(z)<= (1−z) E N by 1−z^N<=(1−z)N. The logarithmic behavior contradicts that estimate. Therefore the mean edge count is infinite.

## 3. Marked-renewal count

For ordinary bridges, mark one renewal vertex. Splitting at that vertex leaves ordinary bridges with the join cleared on each side. Ignoring that additional clearance, their normalized coefficient product is at most b_i b_j=1/(ij), where i+j=n+1. The same endpoint-label combinatorics as above applies. Thus the expected number of marked renewal vertices, conditional on the two extremes being fixed labels, is bounded by
    (1/b_n) sum_{i=2}^{n−1} b_i b_{n+1−i}
  = n sum_{i=2}^{n−1} 1/[i(n+1−i)]
  <= 2 H_n.
The conditioning does not change any statistic invariant under labels, in particular the renewal count. For cleared bridges the generating series with one block marked is sum_{k>=1} k q^k=q/(1−q)^2=c+c². Thus
    E K = 1 + [z^{n−1}] c(z)^2 / c_n
        <= 1 + 36(n−2) sum_{i=2}^{n−1} 1/[i(n+1−i)]
        <= 1 + 72 H_{n+1}.
This proves all assertions.

## 4. What this does and does not settle

The result gives a renewal law with heavy-tailed irreducible block sizes, and rules out linear density of these exact spatial regeneration points in typical angular-volume planar polymers. It is a potential route to sub-ballistic Euclidean span: one would need to prove that a positive probability of macroscopic span forces linearly many renewals, or construct bounded-cost geometric surgeries producing them. There is no deterministic implication from span alone; e.g. a polymer may have two nearly parallel long strands, or closely spaced projected vertices. Such cases need a probabilistic or surgical argument, not assumed away. No diameter exponent or all-tree rationality resolution is claimed.

The comparison with the bridge-renewal method for self-avoiding walks is methodological only; this model's exact angle-volume bridge coefficients and cleared-bridge factorization are proved directly. The analytic proof here is not yet fully formalized in Lean.

## 5. Sharp logarithmic order for the renewal count

The preceding upper bounds have matching logarithmic lower bounds. Indeed every concatenation of two cleared bridges is an ordinary bridge with a specified renewal at their common endpoint. Consequently for the ordinary renewal count R_n,
    E R_n >= n sum_{i=4}^{n−3} c_i c_{n+1−i}
          >= n/1296 sum_{a=2}^{n−5} 1/[a(n−3−a)]
          = (2n/[1296(n−3)]) (H_{n−5}−1)        (n>=7).
Here a=i−2 and the equality follows by partial fractions. The same numerator counts the expected number K−1 of internal renewals of a cleared bridge after dividing by c_n rather than b_n=1/n; since c_n<=b_n the lower bound remains valid. Thus both ensembles have expected number of renewal vertices Theta(log n), with explicit constants. This is an exact order result for the spatial regeneration statistic, not for diameter.
