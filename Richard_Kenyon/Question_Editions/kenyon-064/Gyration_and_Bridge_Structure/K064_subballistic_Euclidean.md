# K064: a sub-ballistic theorem for the Euclidean diameter of planar branched polymers

**Theorem.** Let D_n be the Euclidean diameter of the vertex centers of a uniform planar equal-disk branched polymer with n labeled disks, scaled to unit contact distance. For every fixed epsilon>0 there exist constants c_epsilon,C_epsilon>0 such that
    P(D_n >= epsilon n) <= C_epsilon exp(−c_epsilon n).
In particular E D_n=o(n). This does not determine its conjectural nontrivial growth exponent, and does not settle graph diameter. It is a new qualitative sublinear upper bound rather than another fixed linear coefficient.

The proof is a multi-cut angular-volume surgery combined with the exact logarithmic generating series of directional bridge pieces. All volumes use independent normalized absolute angles dtheta/(2pi) on each edge; the total volume on n labels is (n−1)!, by Kenyon–Winkler. Work off measure-zero cases of extra contacts, coincident projections, vertices on the chosen grid cuts, and cone endpoints. The measure-zero claims follow either from nonconstant analytic dependence on edge directions or from rotating a fixed shape; grid coincidences with a positive prescribed distance from its leftmost vertex have finitely many rotations per pair. Translation is factored out.

## 1. An exponential generating bound for marked clear renewals

Use the fixed horizontal coordinate x. Let R_N be the number of internal clear renewals of an ordinary N-vertex polymer: vertices with all other x-coordinates at least delta=sqrt(3)/2 away and with vertices on each side. As proved independently in K064_cleared_bridge_renewal.md, a fixed pair of distinct labels designated as left and right extremes of an ordinary j-vertex bridge has angular volume (j−2)!/j. Thus its normalized coefficient is b_j=1/j for j>=2.

Mark m different clear renewals and order them by x. Each marked renewal splits the polymer into a left and right tree at that shared vertex: every crossing edge not through the vertex is impossible because its horizontal span would be >=2delta>1, and each side is connected through the vertex. Consequently marking m renewals decomposes the bridge into m+1 ordinary bridges with shared endpoints. Their total edge count is N−1. Ignoring all clearance conditions for an upper bound, the exact label count and angle product argument from the companion theorem gives
    E binom(R_N,m) <= N [z^(N−1)] B(z)^(m+1),                        (1)
where
    B(z)=sum_{j>=2} z^(j−1)/j = (−log(1−z)−z)/z.
Indeed choose ordered internal shared endpoint labels and partition the remaining internal labels among the m+1 pieces; the factor (N−2)!/product (j_l−2)! cancels the ordinary bridge normalizations. The full ordinary bridge coefficient is b_N=1/N. Conditioning on the two extreme labels does not change R_N. By nonnegative coefficients, for 0<z<1,
    E binom(R_N,m) <= N z^(−(N−1)) B(z)^(m+1).                    (2)

## 2. Numerous bounded-occupancy cuts in a ballistic polymer

Fix 0<epsilon<=1 and consider polymers of horizontal span at least epsilon n. Translate the leftmost x-coordinate to zero. Take the interior grid cuts x=5j for positive integers j strictly below the span boundary. There are at least epsilon n/5−1 such cuts. Their closed bands of horizontal radius two have disjoint interiors, and the sum of their vertex occupancies is <=n. Hence for all sufficiently large n there exist at least L=floor(c n) good cuts, for c=epsilon/20, each having at most K=ceil(20/epsilon) vertices within horizontal distance two. For example the total cut count is >=epsilon n/6 for n large and the count of cuts of occupancy >K is at most n/(K+1)<=epsilon n/20, leaving more than epsilon n/20.

Choose any k of these good cuts. Every chosen cut is crossed by at least one tree edge, by connectivity and its being strictly interior. Its crossing edges have both endpoints within horizontal distance one of the cut, so there are at most K such edges: their endpoints are among the at most K vertices of the good band and the induced graph is acyclic. A single unit edge cannot cross two distinct grid cuts. Removing all crossing edges therefore removes m edges, with
    k <= m <= K k,
and produces m+1 connected components. Every component lies entirely in one of the ordered open vertical bands determined by the chosen cuts, since no surviving edge crosses a cut. Every component is incident to a removed edge (except the irrelevant m=0 case); each band can consequently contain at most 2K components because at most K removed edges cross each of its two boundaries.

Order the components by band from left to right, then within each band by its smallest vertex label. This order is deterministic and independent of translations of individual components. For every component, its leftmost and rightmost vertices are well-defined, allowing even a singleton component.

## 3. Finite code for reconstructing the removed crossing graph

The original crossing graph is a tree on the components, with m edges, each joining two adjacent bands (grid cuts are five units apart). We claim that given the ordered list of components modulo translations, the following information can be coded using at most D^m possibilities, for a constant positive integer D depending only on K, not n:
* Partition the ordered component sequence into its original bands. Binary markers in the m inter-component gaps suffice, at most 2^m choices.
* Give the number of crossing edges at each cut (each positive, sum m). At most 2^m compositions of m suffice.
* List, in boundary order and then lexicographic endpoint order, all crossing edges, specifying both endpoints by their component index within the adjacent band (at most 2K choices) and the vertex rank in that component among the vertices at horizontal distance at most one from its appropriate x-extreme (at most K choices for every actually incident side).

The last assertion is essential and follows from the good band condition. For a crossing endpoint on the left of a cut at x=d, its coordinate is in [d−1,d). Its component lies x<d, with rightmost coordinate at least that endpoint; thus the endpoint is within one of the component's rightmost x coordinate. Every candidate vertex within one of that rightmost coordinate lies in [d−2,d), so the whole candidate pool has at most K vertices by goodness. The reflected argument applies on the right. For a nonincident side the candidate pool may be larger, but there is no encoded edge endpoint there. Reconstruction uses the appropriate finite rank in the pool ordered by x. Therefore each actual crossing edge needs at most (2K²)^2 possible endpoint codes. Ordering the list lexicographically fixes all ambiguity. A fixed finite alphabet code with at most
    D^m,  D=4(2K²)^2,
possibilities is enough; one may enumerate all syntactically allowed codes lexicographically, allowing dummy invalid entries, and write their index in base D as m digits. This code uses only integers and component/vertex indices, not the labels of vertices chosen from the entire n-label set, so there is no n-dependent coding cost.

In addition to this finite code, retain the m original absolute angles of the removed edges, taken in the stated deterministic order and directed from left-band endpoint to right-band endpoint. These are genuine coordinates of the original tree angle space, up to reflection of an absolute angle by pi if one's fixed edge orientation differs.

## 4. Serial gluing with angular encoding

Take the ordered list of m+1 original components, preserving all their internal absolute edge angles. Concatenate consecutive components in their order by introducing one spacer vertex and two unit edges from the previous component's rightmost vertex to the spacer and from the spacer to the next component's leftmost vertex. Both new edge directions belong to the cone [-pi/6,pi/6] about the positive horizontal axis. Translate each later component to the prescribed new position of its left endpoint.

This is always a valid strict polymer. In each join the two components lie with horizontal separation at least 2delta>1. The spacer is at horizontal distance at least delta from each component. Its unit edge to an extreme endpoint avoids all the nonpartner disks of that component: if an old nonpartner disk has displacement v from the endpoint, then |v|>=1 and it lies in the inward half-plane while the new unit vector e is in the outward cone, so e dot v <=|v|/2 and |e−v|²>=1+|v|²−|v|>=1 (strict except boundaries). This is the same elementary estimate used in the endpoint extension. Earlier and later components are even farther horizontally. The new tree has N=n+m vertices and m new spacers, every one of which is a clear renewal; a singleton component with joins on both sides causes no problem, since the opposite spacer centers are horizontally separated by at least 2delta.

Encode the original information as follows. For the lth spacer, use the lth base-D digit d_l of the finite code, together with the lth original removed-edge angle theta_l in [0,2pi), to set its first (left-to-spacer) angle to
    alpha_l = −pi/6 + (pi/(3D)) (d_l + theta_l/(2pi)).
This lies in the allowed cone. Choose the second edge angle of each spacer freely in the full cone. On each piece of input space with fixed original tree, selected cuts, component order, candidate ranks and discrete code, the mapping between angle coordinates is just a permutation of the retained internal coordinates, m affine maps of slope 1/(6D), and m new freely chosen angle coordinates in intervals of normalized length 1/6. Accordingly its total output angular measure on the image, counted with multiplicities of markings, is exactly
    d_0^m times the original input measure,  d_0=1/(36D).
The piecewise maps are measurable; all the discrete data take finitely many values for each n. The global shift/translation changes do not affect absolute edge angles or any volume factors.

**Invertibility given the spacer subset.** In the output polymer designate the unordered subset of the m spacer labels. They are clear renewals, and their x order is their insertion order. Deleting them and their incident edges recovers the original m+1 components modulo independent translations, in their prescribed order. At each designated spacer the first new edge (from its left neighbor) recovers its digit and removed original edge angle by the inverse affine map; its second angle was the extra free coordinate. Decode the band markers, crossing-edge counts and endpoint ranks to reconstruct the component crossing tree. Restore all original component positions, up to a common translation, by following that tree and placing each component so its designated crossing endpoints differ by the decoded unit vector. No cycle is present, hence this placement is unique. Restore the crossing edges.

The selected cuts also are recovered uniquely. In the reconstructed original polymer the grid is anchored at its leftmost x coordinate. Each cut lies between consecutive coded bands, and is crossed by at least one decoded edge. Such a unit edge has horizontal span at most one, so it crosses at most one grid line of spacing five. Thus the cut between each band pair is uniquely recovered by its crossing edges. The reconstructed original shape and cut choice recover the original discrete code and directions, even if there were additional unselected good cuts. The output labels at nondesignated vertices recover the original n labels by increasing relabeling when the optional global relabeling described next was used. The ordered spacer labels also are recoverable. It follows that the map is injective for a fixed output polymer and a specified subset of spacer labels (retaining the output's free second angles if one wishes to reconstruct the full product-space input).

## 5. Labeled volume comparison

For each m between k and Kk, let V_m be total angular input measure over ordinary polymers on n given labels with horizontal span >=epsilon n, marked with k chosen distinct good cuts whose removed crossing-edge count is m. This is an integral counting cut-set multiplicities. By the abundance of good cuts,
    sum_{m=k}^{Kk} V_m/(n−1)! >= P(span >= epsilon n) binom(L,k).   (3)

For each m, choose any n-element old-label subset of the N=n+m labels, identify the input n labels with it in increasing order, and assign the other m labels to spacers in arbitrary order. There are binom(N,n)m!=N!/n! such choices. By the invertibility and angular factor just proved, their total output measure counting spacer-subset multiplicity is d_0^m (N!/n!) V_m. On the other hand the full output ensemble has measure (N−1)!, and an output polymer has at most binom(R_N,m) possible marked spacer subsets. Hence
    d_0^m (N!/n!) V_m <= (N−1)! E binom(R_N,m),
or
    V_m/(n−1)! <= (n/N) d_0^(−m) E binom(R_N,m).                  (4)
All multiplicities are now accounted for; in particular selecting the old labels and spacer ordering incurs no residual factorial or n-dependent loss. Combining (2), (3), (4) gives, for any 0<z<1,
    P(span >= epsilon n) binom(L,k)
       <= sum_{m=k}^{Kk} n d_0^(−m) z^(−(n+m−1)) B(z)^(m+1).      (5)

## 6. Entropy dominates the marked-renewal count

Choose alpha>0 sufficiently small depending only on epsilon (and hence c,K,d_0), with alpha<min(c/2,1/K,1/2,e^(−1)). Let k=floor(alpha n) and z=1−alpha. For n large k>=alpha n/2 and L>=c n/2. The elementary binomial bound binom(L,k)>=(L/k)^k gives
    log binom(L,k) >= (alpha n/2) log(c/(2alpha)).
The series B satisfies B(1−alpha)<=2 log(1/alpha). Also z^(−(n+m−1))<=exp(2alpha(n+m))<=exp(4alpha n) because m<=K k<=K alpha n<=n. Take U=max(1,2 log(1/alpha)). Then the sum in (5) is bounded by
    (K k+1) n U exp(4alpha n) (d_0^(−1) U)^(K alpha n).
Since log(1/alpha)/log log(1/alpha)→infinity as alpha→0, we can and do choose alpha so small that
    (1/2) log(c/(2alpha)) >
        4 + K log(d_0^(−1) U) + 1.
Subtracting the logarithm of the binomial lower bound proves that the right side of (5) divided by binom(L,k) is at most (K k+1)n U exp(−alpha n). Absorbing this polynomial factor into a slightly smaller exponential rate and covering finitely many small n gives the claimed exponential tail for horizontal span.

If D_n>=epsilon n then horizontal span or vertical span is >=epsilon n/sqrt(2), since a Euclidean distance vector has at least one coordinate of that magnitude. The two spans have the same distribution by global rotation invariance. A union bound proves the stated exponential tail for D_n. Finally D_n<=n−1 deterministically, so for every epsilon>0,
    E D_n/n <= epsilon + P(D_n>=epsilon n).
Taking limsup and then epsilon decreasing to zero proves E D_n=o(n). QED.

## Scope, attribution, and verification

The result uses the classical total planar-polymer volume formula of Kenyon–Winkler and the exact bridge coefficient derived from it, plus explicit geometric and combinatorial surgery. The source asks for the size/diameter growth of uniform planar branched polymers; a sub-ballistic Euclidean diameter is a genuine qualitative asymptotic upper bound, but it is not a determination of the exponent, not an analogous graph-diameter theorem, and not a full answer if the intended question asks for the exact order. The proof is written, with all angle-volume, inverse, code-size, labeling and asymptotic estimates explicit. End-to-end Lean has not yet been performed. Independent scrutiny of the proof and a primary-literature novelty search should precede publication.

## 7. Explicit logarithmic saving (uniform in the span threshold)

The parameter dependence in the proof can be made quantitative. For all 0<epsilon<=1, set
    K=ceil(20/epsilon)>=20, c=epsilon/20>=1/K,
    D=16K^4, d_0^(-1)=576K^4,
    alpha=K^(−40K),  U=2 log(1/alpha)=80K log K.
Then alpha<min(c/2,1/K,1/2,e^(−1)) and
    log(d_0^(-1) U)
       = log(46080)+5 log K+log log K
       <= 10 log K,
because 46080<20^4<=K^4 and log log K<=log K. Also
    (1/2) log(c/(2alpha)) >= 20K log K − (1/2) log(2K)
                            > 5 + 10K log K
for K>=20. Thus the explicit choice satisfies the entropy inequality in section 6 with margin at least one.

Now take natural logarithms throughout and set epsilon_n=4000 loglog n/log n for all sufficiently large n (so 0<epsilon_n<=1). The good-cut count estimates apply uniformly because epsilon_n n grows without bound. Here
    K <= 40/epsilon_n = (1/100) log n/loglog n,
    log K <= loglog n,
so 40 K log K <= (2/5) log n and alpha>=n^(−2/5)>=n^(−1/2). In particular k=floor(alpha n) satisfies the required floor inequalities for all large n. The polynomial prefactor in (5) divided by the binomial lower bound is at most (n+1)n U, since K k<=n and U<=2 log n. This is negligible compared to exp(−alpha n), giving for all sufficiently large n
    P(horizontal span >= 4000 n loglog n/log n) <= exp(−sqrt(n)/2).
Using both orthogonal projection directions,
    P(D_n >= 4000 sqrt(2) n loglog n/log n) <= 2 exp(−sqrt(n)/2).
Since D_n<=n−1, the expectation bound follows:
    E D_n = O(n loglog n/log n).
These constants are deliberately conservative and not optimized. This independent renewal-surgery proof gives a logarithmic saving over linear bounds, but its expectation estimate is weaker than the previously included convex-hull contraction power bound E[D_n]=O(n^α) for some α<1 in the main K064 manuscript. Its distinct contribution is the exponential upper tail at every fixed positive linear scale (as well as a different proof mechanism); it is not an improvement of that prior expectation exponent. The terminal finite arithmetic checks in SubballisticArithmetic.lean support these explicit parameter inequalities, rather than formalizing the geometric volume proof.
