# Q2 · A direct Partition reduction

[Overview](../README.md) · [Q2](../questions/Q2.md) · [Coverage](../VERIFICATION.md)

[Combined Lean theorem](../lean/RailReduction.lean) · [Graph](../lean/RailGraph.lean) · [Necessity](../lean/RailLower.lean) · [Coordinates](../lean/RailCoordinates.lean) · [Sufficiency](../lean/RailUpper.lean) · [Bags](../lean/RailBags.lean) · [Width certificates](../lean/RailWidth.lean)

Let m = n+1 positive integers x₀,…,xₙ sum to 2T. The same simple graph with the same weights admits a repair of cost at most m in either variant exactly when some subset sums to T.

## Construction

Put Λ = T+3. Run two rails from s to t. At stage i each rail has vertices P, M, Q, with an edge PQ of length 2 and a detour PMQ of length xᵢ+1 per edge. Connect the two P vertices by an edge of length 2T+6, and the two Q vertices by one of length 2T. Consecutive stages have joining edges QᵢPᵢ₊₁ of length 4 on both rails. Connect s to the first P and the last Q to t on each rail with length Λ. Finally add st of weight W = 2Λ + 6n + 2 + 2T.

## Necessity

Each quadrilateral on the P and Q vertices forces one change, since its heavier rung exceeds the other three lengths combined by 2. The quadrilaterals are edge-disjoint. A budget of m therefore leaves the two detours, all interstage links, the terminal links and st unchanged. Assign item i to the rail whose short edge was changed. If a rung was changed, assign it to either rail. On each rail take the detour exactly at its assigned items. Its resulting length is W − 2T plus twice the assigned sum. Consistency at st implies both sums are at least T, so both equal T.

## Sufficiency

Given a partition, lengthen the assigned short edge at stage i to 2+2xᵢ. All other edges keep their lengths. Three real coordinates suffice to realize these lengths in the maximum norm.

1. Use cumulative length on each rail, from 0 at s to W at t. P at stage i has coordinate Λ + 6i plus twice the earlier assigned sum. The two rails differ by at most 2T at each rung.
2. Give the two rails opposite signs. At P use signed magnitude T+3. At Q use signed T−1 for the assigned rail and signed T+1 for the other. Give s and t coordinate 0. The two rung differences are exactly 2T+6 and 2T. The second coordinate changes by at most 4 on links, by 2 on each unchanged short edge and by 4 on each changed one.
3. Give M the midpoint of its P and Q in the first two coordinates and third coordinate xᵢ+1. All other third coordinates vanish. Both detour edges now have exactly their required length.

Every edge is positive. The triangle inequality shows that no walk shortens it. All changes are increases.

## Width and scope

The spine has bags at indices 0 through 4n+4. Give s label 0 and give P⁺, P⁻, Q⁺, Q⁻ labels 4i+1 through 4i+4 in that order. Bag j contains t and all vertices with labels in [j,j+2]. Each triangle gets a pendant bag at the index equal to its P label. The spine bags have size at most four. Moving each M into its parent instead gives path bags of size at most five. Lean checks coverage and connected occurrences for both representations.

The construction uses 6m+2 vertices. The largest weight is 4T+6n+8, so output size is polynomial in the binary input size. A planar drawing puts the detours outside the ladder and draws st outside the resulting boundary. These drawing and encoding observations and the complexity classification of Partition are prose. The formal theorem supplies the reduction equivalence, positive integer weight bound and bag certificates. The polynomial algorithm at pathwidth three is a [separate question](pathwidth_three.md).
