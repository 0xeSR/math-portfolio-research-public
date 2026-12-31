# K064: sub-ballistic graph diameter of two-dimensional hard-disk branched polymers

**Theorem.** Let G_n be the graph diameter of a uniform planar equal-disk branched polymer of n labeled unit-contact disks, sampled by normalized angular volume over all contact trees. For every fixed epsilon>0 there are constants C_epsilon,c_epsilon>0 such that
    P(G_n >= epsilon n) <= C_epsilon exp(−c_epsilon n^(3/4)).
Consequently E G_n=o(n). This is a genuine qualitative graph-diameter asymptotic; the exact power-law exponent and leading order remain unresolved.

The proof uses the exact directional-clear-renewal marking bound and the reversible cone-spacer construction proved in K064_subballistic_Euclidean.md. Unlike that geometric-span theorem, the cuts here are along a long graph-diameter path and no assumption is made about the Euclidean extent of that path. A multiscale branch-depth argument yields cheap graph-intrinsic codes for the attachment vertices after graph cuts, even when they are not Euclidean extremes. This is the central new step.

All contact-tree volumes are normalized angular product volumes d theta/(2 pi), one absolute angle per edge. By Kenyon–Winkler total volume is (n−1)!, and contact cycles/excess tangencies have measure zero. Relevant projection ties and cone boundaries can also be disregarded, as in the companion proof.

## 1. Renewal counting and gluing inputs

Use a fixed auxiliary horizontal coordinate x. A clear renewal is an internal vertex with every other x coordinate at least delta=sqrt(3)/2 away and vertices on both sides. Let R_N count these renewals in a uniform N-vertex polymer. The bridge decomposition argument in K064_subballistic_Euclidean.md yields
    E binom(R_N,k) <= N [z^(N−1)] B(z)^(k+1)
                  <= N z^(−(N−1)) B(z)^(k+1),        0<z<1,       (1)
where B(z)=sum_{j>=2} z^(j−1)/j=(−log(1−z)−z)/z. This uses only exact extreme-label symmetry and splitting at the marked clear renewals; the original bridge coefficient is 1/N.

Given an ordered list of k+1 nonoverlapping component polymers modulo translation, they can always be rejoined consecutively in that order by k new spacers and two edges per spacer, from the rightmost vertex of each component to the spacer and then to the leftmost vertex of the next component. The new edge angles both lie in the cone [−pi/6,pi/6] about the positive horizontal direction. All intercomponent nonedges are separated by horizontal distance at least 2 delta>1, and each spacer avoids the remaining disks by the elementary outward-half-plane estimate from the companion proof. Every added spacer is a clear renewal, and deleting the marked spacers recovers the components in their order. Internal absolute edge angles of components are retained unchanged. These statements include singleton components.

We shall apply this to components obtained by cutting k edges of an original diameter path, with a finite code of at most D_n^k possibilities for the attachments plus k original removed-edge angles. Given the ordered components, code and angles, the original shape is uniquely reconstructible. The code is encoded in k base-D_n digits, one on the first edge angle of each spacer jointly with the corresponding original removed-edge angle, via the affine map theta -> −pi/6+(pi/(3D_n))(digit+theta/(2pi)). The second cone angle is free. Thus the exact angular factor is (36D_n)^(-k). If the output has N=n+k labels, freely choosing the n original labels and the ordered k new labels gives N!/n! choices, and the injectivity for a fixed spacer subset implies the normalized counting bound
    V/(n−1)! <= (n/N) (36D_n)^k E binom(R_N,k),                     (2)
for input angle volume V counting marked cut choices. The label/measure derivation is given in detail in the companion Euclidean proof, and here its hypotheses will be checked for the graph-specific code and inverse.

## 2. Long diameter path and a gap between branch-depth scales

Fix 0<epsilon<=1 and n large, and let the event G_n>=epsilon n occur. For each original tree choose a canonical graph-diameter path P, e.g. the lexicographically first unordered endpoint label pair at maximum distance, oriented from the smaller endpoint label. Let ell=G_n be its edge count; index its vertices 0,...,ell in path order. Removing the path edges partitions the tree into the off-path bushes rooted at these vertices (including each root). Let w_j be the number of vertices in the bush rooted at j and h_j the maximal distance from j to a vertex of its bush. Then
    sum_{j=0}^ell w_j = n,     0<=h_j<=w_j−1,     sum_j h_j<=n.      (3)
For each j the root of a vertex in its bush is its unique projection onto P.

Let S be the least integer >=128/epsilon. For s=1,...,S fix exponents
    delta_s = (1/4) 32^(−(s−1)),      r_s=n^delta_s,
    H_s=r_s^(1/8),                    R_s=r_s².
The intervals of possible medium depths (H_s,R_s] are pairwise disjoint for n>1, since 2 delta_(s+1)=delta_s/16<delta_s/8. By (3), at least one s satisfies
    sum_{j: H_s<h_j<=R_s} h_j <= n/S <= epsilon n/128.
Choose the smallest such s canonically. Partition the long-diameter event into these finitely many strata s. In a stratum use the notation r,H,R without subscripts. Call a branch small if h<=H, medium if H<h<=R, and large if h>R. All scales satisfy r>=n^delta_S and r<=n^(1/4); delta_S>0 is fixed given epsilon.

An edge of P between integer vertices t and t+1, 0<=t<ell, will be called good if it satisfies two conditions:
(i) each endpoint is at path-index distance at least 2 h_j from every medium branch root j;
(ii) the sum of bush masses w_j over |j−t|<=20H+2 is at most M H, where M=1024/epsilon.

The number of edges failing (i) is at most sum_medium (4h_j+4)<=8 sum_medium h_j<=epsilon n/16, since any medium h_j is a positive integer. For (ii), each bush mass contributes to at most 40H+5 different integer windows (rounding down only decreases this bound), hence the sum of the window masses over all t is at most (40H+5)n<=45H n (H>=1). The number failing (ii) is therefore <=45n/M < epsilon n/16. Thus there are at least ell−epsilon n/8>=7epsilon n/8 good cut edges. In particular at least
    L_0=floor(epsilon n/2)
are available on every polymer of the stratum.

Choose any k=floor(L_0/r) distinct good edges and remove them. For large n, k>=L_0/(2r)>=epsilon n/(8r), k<=n/r, and k tends to infinity. This partitions the tree into k+1 components, the consecutive blocks of the original diameter path, each carrying all the bushes rooted at its own segment. Component ordering is the original path order, which is uniquely determined by the input path orientation. The marked cut set may be chosen in at least binom(L_0,k) ways for each original polymer of the stratum.

## 3. Graph-intrinsic cheap endpoint codes

An interior block has original path segment [a,b] with a<=b, and its two original attachment vertices are a,b (they may coincide for a singleton path segment). Every interior block that contains no large branch is called a good block. All other blocks, including the first and last, are called bad. By (3), the number of roots with h_j>R is at most n/R, and hence the number of bad blocks is at most
    b_0=ceil(n/R)+2.                                                (4)
Only the good cut edges were removed, so for every good block and every j in its path segment,
    h_j <= H + (j−a)/2,      h_j <= H + (b−j)/2.                      (5)
Indeed small branches obey both immediately; medium branches satisfy h_j<=(j−a)/2 and h_j<=(b−j)/2 by goodness of the left and right boundary cut endpoints; large branches are absent.

Consider an intrinsic graph diameter of such a block, with endpoint vertices U,V whose projections onto the block path segment have indices p<=q. Their distances from their respective projections are bounded by h_p,h_q. The graph distance between U,V is at most h_p+(q−p)+h_q; if p=q this remains an upper bound even if their branch paths have a common initial segment. Since the component contains the path from a to b, its diameter is at least b−a. By (5),
    b−a <= d(U,V)
         <= h_p+(q−p)+h_q
         <= b−a+2H − [(p−a)+(b−q)]/2.
Thus (p−a)+(b−q)<=4H. Again by (5), h_p<=3H and h_q<=3H. It follows that
    d(U,a)<=7H,     d(V,b)<=7H.                                     (6)
This holds for every intrinsic diameter pair and also for a one-vertex or very short segment. The case of a singleton component is handled by taking its unique vertex as both diameter endpoints.

For reconstruction choose a canonical graph diameter pair of the component itself using its current vertex labels, and list by increasing label every vertex at graph distance <=7H from at least one of those two endpoints. By (6) this list contains both original attachment vertices a,b. Moreover any vertex in this list is within distance 14H of a or b by the triangle inequality, so its projection on P has index within 14H of the corresponding endpoint (the unique path to that endpoint passes through that projection). The component masses of all such vertices are bounded by the two local windows at the corresponding cut edges. Those windows have radius 20H+2 and include the 14H projections even though the endpoint index differs by one from the cut index t. Condition (ii) thus bounds the candidate pool size by 2 M H. Set
    B_0=ceil(2 M H).
Both input attachments are recoverable by two ranks in a list of this bounded size, computed intrinsically from the component after it has been translated and serially reglued. The order of a,b is encoded by their designated left/right ranks and need not agree with their geometric x order. For a bad block simply encode its existing attachment vertices by ranks among all its component vertices, taking at most n values. The first and last blocks need only one rank each; unused slots can be filled by a fixed dummy value.

Given the ordered components, the entire restored crossing graph always consists of an edge from each block's designated right attachment to the next block's designated left attachment, since all cuts were on one path. No further topological code is necessary. Encode the good/bad flags, at most two attachment ranks per block, and pad any unused slots. The number of possible codes is bounded by the integer
    T_n = 2^(k+1) B_0^(2(k+1)) n^(2 b_0).
This is uniform over the component shapes and labels: pad with B_0 possibilities for all blocks and n² additional possibilities for each bad block, and enumerate all flags with at most b_0 bad blocks; invalid entries are harmless. Define
    D_n=ceil(T_n^(1/k)).
At fixed epsilon, uniformly over the finite scales,
    b_0/k = O_epsilon(1/r) + O(1/k),
    log D_n <= log 2 + 2 log B_0 + O((log B_0)/k)
                         + O_epsilon((log n)/r) + O((log n)/k) + O(1)
             <= (1/4) log r + O_epsilon(1)                         (7)
for large n, since H=r^(1/8), r>=n^delta_S, and k>=epsilon n/(8r). For a completely discrete encoding, enumerate all allowed flag/rank strings lexicographically within T_n possibilities, and express the index in k base-D_n digits. No endpoint rank over the entire n-label set is needed for a good block. This is the essential logarithmic entropy saving relative to coding arbitrary attachment vertices.

## 4. Exact inverse and volume comparison

For each such marked graph-cut input, perform the cone-spacer serial gluing from section 1 in the component order along P; the chosen geometric rightmost/leftmost vertices for gluing need not be the original graph attachments. Preserve internal edge angles and original removed-edge angles, orienting the latter from the earlier to the later component in path order. Encode the k base-D_n digits on the first spacer edges, one per original removed edge in that order, together with these original angles. The second spacer angles are freely chosen in the cone.

Given the output and the designated subset of k spacer labels, deleting those spacers recovers all original components modulo translations, in horizontal order, with the old labels. The first spacer angles decode the finite code and k old crossing angles. The good candidate pools are computed from the intrinsic canonical diameter pair in each recovered component and the known H, and bad pools from full component vertices; all rank choices decode uniquely. Restore the edge between the right coded attachment of each component and the left coded attachment of its successor with the decoded original angle. Since the component graph is a path (hence a tree), one may fix the first component's translation arbitrarily and place each successive component uniquely by the restored edge. All original coordinates are thereby recovered up to common translation. The original marked cut edges are precisely those restored edges. If desired, recompute the canonical diameter path and selected scale from the reconstructed original tree to check consistency; no ambiguity remains. The affine maps are piecewise on finitely many discrete code/tree/cut/candidate configurations, with the same angular factor (36D_n)^(-k); the k free second angles are retained by the inverse product-space map. Increasing relabelings used in the volume comparison preserve the intrinsic label-rank conventions.

This verifies the invertibility and geometry hypotheses of (2). Let p_s be the probability of the long-diameter stratum with scale s. Its input volume counting all k cut sets is at least (n−1)! p_s binom(L_0,k). Apply (2) and then (1) to obtain
    p_s binom(L_0,k) <= n (36D_n)^k z^(−(n+k−1)) B(z)^(k+1)
      for all 0<z<1.                                                (8)

## 5. The entropy calculation

Take z=1−1/r for r>=2. Then B(z)<=2 log r; also z^(−(n+k−1))<=exp(2(n+k)/r). Since k>=epsilon n/(8r), the logarithm of this last factor is O_epsilon(k). The binomial lower bound binom(L_0,k)>=(L_0/k)^k>=r^k gives
    log binom(L_0,k) >= k log r.
By (7), the log right side of (8) is at most
    log n + k[(1/4)log r+O_epsilon(1)]
          + O_epsilon(k) + (k+1) log(2 log r).
As r>=n^delta_S and k>=epsilon n^(3/4)/8, for fixed epsilon the terms O_epsilon(k), k log log r and log n are o(k log r), uniformly over the finitely many scales. Therefore for all sufficiently large n
    p_s <= exp(−(1/2) k log r)
         <= exp(−(epsilon delta_S/16) n^(3/4) log n).
Summing over at most S strata proves the claimed tail (weaken to exp(−c_epsilon n^(3/4)) and absorb finitely many small n). As G_n<=n−1 deterministically, E G_n/n <= epsilon+P(G_n>=epsilon n), so the limit is zero. QED.

## Scope and novelty

This is a new written sub-ballistic graph-diameter result conditional only on the classical exact planar-polymer total volume, not on any unresolved conjecture. It builds on the already independently reviewed clear-renewal and serial-cone-surgery machinery. It differs from the prior Euclidean convex-hull power upper bound and from earlier graph linear coefficients: it treats the intrinsic tree metric and gives vanishing linear ratio. However it does not determine the exact power law, and the full broad original Kenyon–Winkler diameter question remains partial. A full independent review and primary-literature novelty check should precede public claims. No end-to-end Lean proof is claimed.

## 6. Stronger fixed-scale exponential tail by AM–GM encoding

The fixed-epsilon stretched-exponential tail above can be strengthened to a true exponential tail in n. Instead of n-dependent scales take
    r_* = exp(1000/epsilon),  r_s=r_*^(32^(s−1)),
    H_s=r_s^(1/8),            R_s=r_s²,             1<=s<=S.
These are now finite constants for fixed epsilon. The medium intervals are still disjoint since H_(s+1)=r_s^4>R_s=r_s². All preceding good-cut, slope and localization arguments apply for large n, with k=floor(L_0/r), k>=epsilon n/(8r). Improve the code count for bad blocks by using their actual component sizes.

Given the ordered recovered component list, write s_i for its component sizes (sum s_i=n). For a flag pattern with b bad blocks, their total rank count is bounded by product_bad s_i² <= (n/b)^(2b) by arithmetic-geometric mean; for b=0 use the empty product one. For n sufficiently large, b<=b_0=ceil(n/R)+2<=2n/R<n/e. Since x log(n/x) increases on [0,n/e], the log of this product is at most
    2 b_0 log(n/b_0) <= (4n/R) log R.
Thus the total number of allowable strings over all flags is at most
    T_n' = 2^(k+1) B_0^(2(k+1)) exp[(4n/R) log R].
The code enumeration may depend on the ordered component sizes, which are available before decoding from the recovered list. For each flag pattern give the bad-block ranks exactly s_i choices and the good-block ranks B_0 padded choices; lexicographically enumerate the resulting strings (dummy invalid entries allowed). This makes the AM–GM bound usable by the same inverse, with no hidden variable-size alphabet issue. Use the uniform base D_n'=ceil((T_n')^(1/k)) for the current n and scale. It is determined before decoding. Since k>=epsilon n/(8r), for large n (so the factor (log2+2log B_0)/k<=1),
    log(36 D_n')
       <= (1/4) log r + log(144)+2 log(3M)+1 + (64/(epsilon r)) log r.
Here we used B_0<=3 M H, H=r^(1/8), and the factor at most two from the ceiling of the code base. The middle constant is <=25/epsilon because M=1024/epsilon and log x<=x−1 for x>=1. With log r>=1000/epsilon and r>=exp(1000/epsilon), the two additional terms are bounded respectively by .025 log r and .001 log r. Hence
    log(36 D_n') <= .3 log r.
With z=1−1/r, the z factor in (8) costs at most 4n/r<=32k/epsilon<=.032 k log r, and the B factor costs at most 2k log(2 log r)<=.02 k log r for log r>=1000. The factor n in (8) is negligible for fixed r and n large. These bounds leave a margin larger than .5 k log r against the binomial lower bound k log r. Thus p_s<=exp(−.5 k log r). Because there are finitely many fixed scales r, k>=epsilon n/(8r) gives
    P(G_n>=epsilon n) <= C_epsilon exp(−c_epsilon n)
for suitable strictly positive constants. This strengthens the theorem's original stretched-exponential tail, while still leaving the exact graph diameter exponent open.

## 7. Quantitative logarithmic saving: E G_n=O(n/loglog n)

The original n-dependent scales in sections 2–5 already yield an explicit shrinking threshold. Take natural logarithms and, for all sufficiently large n, let
    epsilon_n=2000/loglog n <=1.
Then S=ceil(128/epsilon_n)=O(loglog n), and the smallest exponent in the original scale family satisfies
    delta_S = (1/4)32^(−(S−1))
            >= (1/4) exp[−128 log(32)/epsilon_n]
            >= (1/4) (log n)^(−1/3).
For the last inequality, use log 32<4 and 128*4/2000<1/3. Hence uniformly over all the selected scales,
    log r >= (1/4)(log n)^(2/3),        r<=n^(1/4).
The good-cut availability and floor inequalities remain uniform: epsilon_n n tends to infinity, and k>=epsilon_n n^(3/4)/8. Set M=1024/epsilon_n=O(loglog n). In the original code estimate (7), the terms beyond (1/4)log r are bounded by O(1+log M+(log B_0)/k+(log n)/(epsilon_n r)+(log n)/k). Each is o(log r) uniformly by the displayed lower bound on r and k, plus log B_0=(1/8)log r+O(1+log M). The z factor costs O(k/epsilon_n)=O(k loglog n)=o(k log r); the B factor costs O(k loglog r)=o(k log r). Finally log n=o(k log r). Thus (8) and its binomial denominator give
    p_s <= exp(−(1/2) k log r)
uniformly in all strata for large n. The product k log r is at least
    (epsilon_n/32) n^(3/4) (log n)^(2/3),
which exceeds 2 n^(3/4) for all sufficiently large n. Summing over S=O(loglog n) strata yields, conservatively,
    P(G_n>=2000 n/loglog n) <= exp(−n^(3/4)/2)
for all sufficiently large n. Since G_n<=n−1, it follows that
    E G_n = O(n/loglog n).
This is an explicit vanishing-ratio estimate for graph diameter, not an identification of a fixed power exponent. The finite comparison 128*4/2000<1/3 is checked below in Lean, while the analytic and geometric proof remains written.
