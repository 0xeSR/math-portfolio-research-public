# Two-predecessor exclusion bound and Euclidean diameter corollary

There is a further explicit bound from the all-size gyration recurrence. For independent uniform planar polymers of sizes i,j,
  E A_{i,j} <= pi +(i+j−2) ell +(i−1)(j−1) gamma,
where
  ell = pi/3+sqrt(3)/2,
  gamma = pi/18 + 2 sqrt(3)/3 − 1/(2 pi).
Consequently
  limsup_{n→∞} E S_n/n³ <= gamma/(12 pi)
and, for Euclidean center diameter D_n,
  limsup E D_n/n <= (gamma/pi)^{1/3} < 18/25 = 0.72.
This is a strict linear coefficient bound, not sublinear growth or an asymptotic exponent.

Proof. Root the two contact trees and order their vertices so parents precede children, say a_1,...,a_i and b_1,...,b_j. Build U_{i,j}, the union of unit balls centered at the i j pair differences, by lexicographic order of pairs (a,b). The first contributes area pi. A pair with exactly one nonroot coordinate has a preceding center distance one away, formed by replacing the nonroot vertex by its parent. Its newly contributed area is at most the area of one unit disk not covered by a unit disk at distance one, namely ell. For a pair with both coordinates nonroot, there are two such preceding centers. The vectors to these centers have length one; their directions are independent uniform conditional on the shapes modulo global rotation, because the two polymers have independent rotations. Pair ordering and roots are chosen by labels/tree only, not by rotations. For a point of radius r≤1 in the new disk, a previous disk centered at a uniform unit direction covers it with probability arccos(r/2)/pi. Thus the expected newly contributed area is bounded by
  gamma = 2 pi integral_0^1 r[1−arccos(r/2)/pi]^2 dr.
The two coverage events are independent conditional on the two shapes modulo rotation. This argument gives an upper bound, since other previously added disks can only decrease the added area. Substitute r=2 sin t, t∈[0,pi/6], and integrate 4 pi sin(2t)(1/2+t/pi)^2 term by term to get the displayed gamma. There are exactly (i−1)(j−1) pairs with both nonroot coordinates, i+j−2 with exactly one nonroot coordinate, and one pair of roots. This proves the bound. Now sum it using the gyration identity from K064_excluded_area_and_perimeter.md and sum i(n−i)=(n³−n)/6; the leading term is gamma n³/(12 pi).

For the diameter comparison, choose a pair of vertices achieving D and its tree path realized as a polygonal path of unit edges. Orthogonally project onto the line through the pair, with endpoint coordinates 0 and D. Write m for the projection of the full-polymer centroid. The integral of the nonnegative function (x−m)^2 along the unit-speed polygonal path is at least its integral over x∈[0,D]: projected speed is at most one and the continuous projection covers that interval (equivalently, apply the one-dimensional area formula, or split the path into its monotone projected edge intervals). On each unit edge the squared projection difference is convex, so that edge integral is at most the average of the values at its endpoints. Summing gives an upper bound by the sum of squared projection differences over the distinct path vertices, in turn bounded by S. Therefore
  S >= integral_0^D (x−m)^2 dx >= D³/12.
Holder's inequality yields E D <= (12 E S)^{1/3}, giving the claimed linear coefficient. For its strict rational comparison use pi>314/100, pi<22/7, sqrt(3)<1733/1000. These imply gamma/pi = 1/18+2sqrt(3)/(3 pi)−1/(2 pi²) < 1/18+2(1733/1000)/(3(314/100))−1/(2(22/7)^2) < (18/25)^3, with the last rational inequality checked exactly in DiameterCoefficient.lean.

The full geometric and analytic proof is written; Lean checks only this terminal rational inequality. No claims are made about the actual diameter exponent.
