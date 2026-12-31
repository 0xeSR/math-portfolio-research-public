# Exact integrated overlap-component count for two planar polymers

This supplementary result applies to any two fixed strict equal-disk tree polymers, without taking an angular average. Put K_i = union of the i closed radius-1/2 disks of the first polymer, and K_j similarly. Write C(x) for the number of connected components of K_i intersect (x+K_j). Then
  integral_{R²} C(x) dx = pi(ij/2 + (i+j)/4).                          (1)
In particular their excluded area A_{i,j} obeys
  A_{i,j} <= pi(ij/2 + (i+j)/4).                                      (2)
Together with the exact gyration identity in K064_excluded_area_and_perimeter.md this gives
  E S_n <= (n³−n)/24 + n(n−1)/8,
so limsup E S_n/n³ <= 1/24.

Proof. For almost every translation x no cross-disk pair has a pure tangency, no two distinct original tangency points from the two polymers coincide, and no original tangency point lies on a cross disk boundary. These excluded sets are finite unions of circles and points. In a generic translation, decompose the intersection into convex lenses, one for each intersecting cross pair of disks. Each lens is a disk-like convex region with nonempty interior; different lens interiors are disjoint. They meet only at a contact point of adjacent original disks in one of the two polymers, and that contact point must lie inside one disk of the other polymer. No triple lens meeting occurs under genericity: original disk tangencies have only two incident disks, and a simultaneous tangency of the other polymer at that exact point is excluded.

Each of the original unions K_i, K_j has connected complement, because it is a tree of disks joined at single tangent points: deleting a terminal disk leaves a smaller such union, and adding a disk at exactly one point cannot create a bounded complementary component (equivalently, use the nerve theorem for finite convex compact sets, whose nerve here is a tree, and planar Alexander duality). The complement of their intersection is the union of these two connected complements; they share the exterior of a sufficiently large disk, so that complement is connected. The finite collection of convex lenses has a nerve which is a graph (no triple meetings) and models the homotopy type of its union by the nerve theorem for finite convex compact sets. Connected complement in the plane implies vanishing first Betti number by Alexander duality. Thus the nerve graph is a forest, and C(x) equals the number of nonempty lenses minus the number of lens contacts.

Each lens occurs exactly on a disk of translations of radius one, hence its translation measure is pi. Each contact between two lenses arising from a fixed original tangency in K_i and a fixed disk of K_j occurs exactly when that tangency lies inside the translated disk; its translation measure is pi/4. There are (i−1)j possibilities of this kind, and (j−1)i of the reversed kind. The finite sum of these measures gives
  integral C(x) dx = pi ij − (pi/4)[(i−1)j+(j−1)i]
                  = pi(ij/2+(i+j)/4).
The indicator of nonempty intersection is <= C(x), proving (2) because its translation set is the excluded region. The gyration corollary follows by substituting (2) into the all-size exact recurrence and using sum_{i=1}^{n−1} i(n−i)=(n³−n)/6. These arguments are written proofs; no full Lean formalization is claimed. Equation (1) can also be recovered from the planar principal kinematic formula for Euler characteristic in this special contact-tree setting. It is not a proof of the diameter exponent.
