# K064: one spatially irreducible block contains almost all polymer edges

This strengthens the cleared-bridge renewal theorem in K064_cleared_bridge_renewal.md from logarithmic expected renewal count to a quantitative condensation theorem. It remains a structural statement rather than an exact diameter exponent.

For a uniform ordinary planar polymer with n vertices, use a fixed horizontal axis and designate its two extreme vertices as endpoints. Cut at every internal renewal vertex (all other vertices have horizontal coordinate at distance at least sqrt(3)/2 from that of the renewal vertex), retaining the shared vertex in both consecutive pieces. Let M_n be the maximum edge count of a piece. Then
    E[(n−1)−M_n] = O(n/log n).
In particular M_n/(n−1)→1 in probability and in mean. The same holds for a uniform cleared bridge. Thus nearly every edge belongs to a single spatially irreducible piece, despite the expected order-log n count of renewal vertices. No claim is made that this piece has small Euclidean or graph diameter.

## 1. Coefficient estimates

Use edge counts N=n−1; write C(z)=sum_{k>=1} C_k z^k and Q(z)=sum_{k>=1} Q_k z^k for the cleared-bridge and cleared-irreducible series. The companion theorem gives
    C_k <= 1/(k+1)    (k>=1);
    C_k >= 1/[36(k−1)]    (k>=3);
    Q = C/(1+C),    Q_k>=0,    sum Q_k=1.
In particular, for 0<z<1, nonnegative coefficients and differentiation give Q'(z)=C'(z)/(1+C(z))². Directly from k C_k<=1,
    C'(z) <= 1/(1−z).
From the coefficient lower bound C(z)>=c log(1/(1−z)) for z sufficiently close to one, with an absolute c>0 (sum the lower bound through k<=floor(1/(1−z)) where z^k is bounded below by a positive constant). Hence
    Q'(z) <= K/[(1−z) log²(1/(1−z))]
near one, for an absolute K.

Take z=e^(−1/m), m>=2. For k<=m, z^k>=e^(−1); also 1−e^(−1/m) is comparable to 1/m. Therefore
    sum_{k<=m} k Q_k <= e z Q'(z) = O(m/log² m).                   (1)
All estimates are elementary on convergent nonnegative power series; no coefficient Tauberian theorem or pointwise irreducible asymptotic is assumed.

For M>=1, expand (1+C)^2 to bound its coefficients:
    [z^M](1+C)^2 = 2 C_M + sum_{j=1}^{M−1} C_j C_{M−j}
       <= 2/(M+1) + sum_{j=1}^{M−1} 1/[(j+1)(M−j+1)]
       <= 2/(M+1) + 2 H_{M+1}/(M+2)
       = O(log(M+1)/(M+1)).
This follows by partial fractions, with empty sum when M=1.

## 2. Condensation in cleared bridges

Consider a cleared bridge of N edges conditioned on its total size. Its blocks form an ordered nonempty sequence with exact product coefficients Q_k, normalized by C_N. Let T_N be the total edge count of all blocks with at most floor(N/2) edges. To mark one such block of size k, choose it with coefficient Q_k and choose arbitrary sequences on either side with generating series 1/(1−Q)=1+C. Weighting the mark by k gives
    E[T_N] = C_N^(−1) sum_{k<=floor(N/2)} k Q_k [z^{N−k}](1+C)^2.
For k in this range M=N−k>=N/2, so the coefficient bound above is O(log N/N). Since C_N>=1/[36(N−1)], equation (1) now gives
    E[T_N] = O(log N) O(N/log² N) = O(N/log N).
If there is a block larger than N/2 it is unique and N minus its size equals T_N. Otherwise T_N=N. In all cases N−M_{N+1}<=T_N. This proves the claimed expected edge deficit for cleared bridges, and convergence in probability follows by Markov's inequality.

## 3. Transfer to all ordinary polymers

Use the two-endpoint injection of the companion theorem: independently add a new left and new right disk with edge directions within pi/6 of the outward horizontal directions. For an ordinary polymer of n labeled vertices, the resulting cleared bridges on n+2 labels with the new extrema specified have normalized coefficient at least 1/(36 n), while the full cleared-bridge coefficient is at most 1/(n+2). Thus the image has conditional probability at least 1/36 under the uniform cleared bridge law of that size. Because the construction is an injective product-angle map and both cone factors equal 1/6 independently of the original shape, its image law is exactly the extension of a uniform ordinary polymer by independent cone angles.

Every internal renewal of the old polymer remains a renewal in the extended polymer: new extrema are horizontally beyond the old extrema by at least delta. Conversely a new internal renewal may arise only at one of the two old extrema, because clearance of every old internal vertex is unchanged. Therefore removing the two new terminal vertices from the extended bridge preserves its giant piece after deleting at most two of its edges; old renewals cannot split any surviving extended piece. In particular if M_ext is the longest irreducible piece after extension,
    (n−1)−M_n <= (n+1)−M_ext.
Conditioning a nonnegative variable on an event of probability at least 1/36 multiplies its mean by at most 36. Apply this to the cleared-bridge edge deficit proved above. It gives E[(n−1)−M_n]=O(n/log n), as asserted.

The proof uses exact angle-volume counts and elementary series inequalities. This is a full structural condensation theorem; the main original Kenyon–Winkler question on sizes and diameters remains unresolved. In particular a bound on the diameter of the giant irreducible piece is still required. No full Lean formalization is claimed.
