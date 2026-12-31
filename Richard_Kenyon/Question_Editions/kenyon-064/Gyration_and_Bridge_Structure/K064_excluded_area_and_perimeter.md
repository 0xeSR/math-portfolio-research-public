# K064: exact finite-size relations for Euclidean gyration and graph distances through excluded regions

**Source question:** Kenyon–Winkler, *Branched Polymers*, §8 Q3, asks for the expected diameters of uniform planar branched polymers. The following establishes two exact all-size moment identities and a comparison of the two metrics. It does not determine the diameter exponent.

Rescale disks to unit contact length. Let P_m be the uniform angular-volume ensemble on m labeled disks, with all trees included; its total normalized angular volume is (m−1)!. Translation is factored out, but global orientation is uniform. Let X_v be its vertex centers, c_m their centroid, and define
  S_m = sum_v |X_v-c_m|²;
  W_m = sum_{unordered {u,v}} d_T(u,v)
where d_T is graph distance. For independent P_i,P_j, set
  U_{i,j} = union_{a in P_i,b in P_j} B(X_a−X_b,1),
and let A_{i,j}, L_{i,j} denote its area and boundary length (including any holes). Both quantities are invariant under translating either polymer.

**Theorem.** For every n>=2,
  E S_n = (1/(2 pi)) sum_{i=1}^{n−1} E A_{i,n−i},                       (1)
  E W_n = (n/(4 pi)) sum_{i=1}^{n−1} E L_{i,n−i}.                       (2)
Consequently E W_n <= n E S_n. Equivalently, for two specified distinct labels,
  E d_T(u,v) <= E |X_u−X_v|².                                         (3)
Also
  liminf_{n→∞} E S_n / n² >= (1+pi/4)/8.                               (4)

## 1. Gaussian-confinement forest identity and gyration recurrence

The analytic input is Brydges–Imbrie, *Branched polymers and dimensional reduction*, Annals Math. 158 (2003), 1019–1039, Theorem 3.1 (the forest-root formula), https://annals.math.princeton.edu/2003/158-3/p07 and author's primary PDF https://uva.theopenscholar.com/files/john-imbrie/files/brydgesimbrieannals2003.pdf , pp. 1029–1030. Their Corollary 4.1 takes the confinement parameter to zero and retains the zeroth-order independent-component contribution. Here retain its first-order correction.

For s>0 take f(t)=exp(−s sum_v t_v) product_{a<b} U(t_ab), with U(t)=1_{t>=1}, t_v=|X_v|² and t_ab=|X_a−X_b|². To apply the smooth formula first replace U by smooth increasing approximations with U(0)=0 and derivative supported in a shrinking interval around one; use cutoff/tail approximation for the Gaussian. Forest edge integrations converge to angular measure d theta/(2 pi), since in polar coordinates d²x/pi times delta(|x|²−1) gives exactly that measure. Nonedge indicator discontinuities lie in measure-zero subsets in these coordinates: within a component every nonedge has a path of at least two edges whose resultant distance is a nonconstant real-analytic function of the edge angles; between components, the difference of independent translations has a density. The dominated convergence justification uses bounded edge lengths and Gaussian translation tails, separately for finitely many forests, with bounded probability/radial edge measures. This is the same hard-core smoothing as Brydges–Imbrie section 5, here with finite Gaussian confinement. For n>=2, f(0)=0.

The forest-root formula sums over acyclic graphs with one root per component and derivatives in their edge variables and root variables. The latter bring a factor −s for each root, independent of the root choice. Thus, after removing the common overall sign (−1)^n from the formula's vertex normalization, a forest with k components has sign (−1)^k. For a component of m vertices there are m root choices. Factor translations out by centroid c; a change from a specified root position to c for a fixed shape is a translation with Jacobian one. Use
  sum_v |X_v|² = S_m + m |c|².
The root factor m s exactly normalizes its centroid law with density (m s/pi) exp(−m s |c|²). Different components' independent centroid laws are then restricted to configurations with no cross-component disk overlaps.

Write a_m=(m−1)!, h_m=E S_m, and fix a partition of the n labels into blocks of sizes m_1,...,m_k. Its unsigned contribution in the forest formula is exactly
  (product_l a_{m_l}) E[ exp(−s sum_l S_{m_l}) 1_{no cross overlap} ], (5)
where shapes are independent uniform polymers and centroids are independent Gaussians as above. The signed sum over all partitions equals zero for n>=2 (and is −1 for n=1).

For fixed i,j, the difference of two independent centroid variables has density
  (s i j / (pi(i+j))) exp(−s i j |x|²/(i+j)).
Conditional on shapes, their overlap event is precisely membership of this difference (up to a sign) in the translated union U_{i,j}. All shapes have bounded diameter <= n−1, so for fixed n this region lies in a fixed bounded disk. Consequently its probability is
  (s i j / (pi(i+j))) A_{i,j} + O_n(s²),
uniformly in the shapes. Distinct pair-overlap events have joint probability O_n(s²), also uniformly: for disjoint pairs this is independence; for a pair of edges sharing one component condition on its centroid, and bound the two independent other centroid densities by O_n(s). Inclusion-exclusion truncated after pairs then gives the probability of at least one overlap to first order, with O_n(s²) error. Since every S_m is bounded for fixed n, expanding the Gaussian shape factor in (5) gives the exact first-order expansion of the normalized unsigned contribution:
  1 − s[ sum_l h_{m_l} + sum_{l<q} b_{m_l,m_q} ] + O_n(s²),
where
  b_{i,j} = i j/(pi(i+j)) E A_{i,j}.
No uniformity as n→∞ is required; all subsequent operations are coefficientwise finite.

The coefficient of s in the signed forest sum vanishes for every n. To unpack this use formal exponential generating functions. Let
  A(z)=sum_{m>=1} a_m z^m/m! = sum_{m>=1} z^m/m,
  H(z)=sum_{m>=1} a_m h_m z^m/m!,
  B(z)=(1/2) sum_{i,j>=1} a_i a_j b_{i,j} z^{i+j}/(i! j!).
For the one marked block term, the sign of that block is minus and all other blocks have ordinary signed set-partition series exp(−A(z)). For the two marked distinct blocks, their signs multiply to plus, and division by two avoids order duplication. Hence the vanishing linear coefficient is precisely
  exp(−A(z)) [H(z)−B(z)] = 0.
The prefactor has constant term one, so H=B. Equating degree n and substituting a_m/m!=1/m yields
  h_n/n = (1/2) sum_{i+j=n} b_{i,j}/(ij)
        = (1/(2 pi n)) sum_{i+j=n} E A_{i,j}.
This proves (1).

## 2. Surface gluing and graph Wiener index

For a fixed polymer T with a distinguished edge, deletion of that edge gives two labeled polymers P_i,P_j. Conversely take two independent angular-volume polymer shapes for a fixed bipartition of the labels, and choose a contact between one disk in each. Such a contact can be implemented by an appropriate relative translation along the boundary of their excluded region U_{i,j}. This boundary consists of exposed arcs of unit circles centered at pair differences; the center identifies the contact pair. At almost every boundary point there is a unique such center and pair, because distinct circles intersect only finitely. Coincident centers from distinct pairs occur only on a zero angular-volume subset: within independent polymer shapes, any two distinct pair differences would force equality of nonzero displacements whose directions have independent uniform global rotations, except impossible equal-center cases within one polymer. Thus boundary length divided by 2 pi is exactly the angular gluing measure summed over contact pairs. Boundary corner points correspond to extra contacts and have zero arc measure. The global shape angular coordinates and the new edge-angle coordinate are product coordinates on the resulting tree, with unit Jacobian; root conventions can be chosen separately for each contact pair since all angle coordinates are absolute orientations.

For ordered sizes i+j=n, choose the i-subset in binomial(n,i) ways. Each undirected split is counted twice over all sizes. The total normalized volume of marked-edge polymers weighted by i j is thus
  (1/2) sum_{i+j=n} binomial(n,i) a_i a_j i j E[L_{i,j}/(2 pi)].
In each tree, summing i j over its edges equals W_n: an unordered vertex pair contributes exactly once for every edge of its unique path. Divide by (n−1)! and simplify binomial(n,i)a_i a_j i j=n! to obtain (2).

The same argument without the weight i j gives a third normalization check:
  sum_{i+j=n} E L_{i,j}/(i j) = 4 pi(1−1/n),
because each tree has n−1 choices of its marked edge.

## 3. Comparison and asymptotic corollary

For any finite union U of unit disks, Area(U)>=Length(boundary U)/2. Indeed for each circle keep its exposed boundary arcs. Within the corresponding closed Voronoi region of its center, the radial sector under each exposed arc has area one-half its arc length, by polar integration. The Voronoi region is convex and contains both the center and its exposed arc; all those radial sectors lie within U and overlap other sectors across different centers only on boundaries. Summing proves the claim (coincident centers may simply be removed). Thus (1) and (2) give E W_n<=n E S_n. The exact relation sum_{u<v}|X_u−X_v|²=n S_n and permutation invariance of the ensemble prove (3).

Let K_i be the union of the original closed disks of radius 1/2 around the centers of P_i. Their interiors are disjoint, so Area(K_i)=i pi/4. The excluded region U_{i,j} equals K_i + (−K_j), a Minkowski sum. The planar Brunn–Minkowski inequality therefore gives
  A_{i,j} >= pi/4 (sqrt(i)+sqrt(j))²
pointwise. Substituting into (1) yields
  h_n >= (1/8) sum_{i=1}^{n−1} (n+2 sqrt(i(n−i))).
Divide by n² and pass to the elementary Riemann integral integral_0^1 sqrt(x(1−x)) dx=pi/8 (substitution x=(1+cos t)/2). This proves (4).

## 4. Independent elementary small-order checks

For n=2, U_{1,1} is a unit disk, so (1) gives h_2=1/2; (2) gives W_2=1.

For n=3, U_{1,2} is the union of two unit disks whose centers are distance one apart. Its area is 4 pi/3+sqrt(3)/2 and perimeter 8 pi/3. Formula (1) gives h_3=4/3+sqrt(3)/(2 pi), while (2) gives W_3=4. Independently, on the only three-vertex unlabeled tree the angle theta between incident rays is uniform on [pi/3,5pi/3]. Integration gives E cos(theta)=−3sqrt(3)/(4 pi), so the sum of the three squared pair distances has mean 4+3sqrt(3)/(2 pi), and division by 3 agrees. Its three graph distances are deterministically 1,1,2. The unweighted marked-edge normalization also gives exactly n−1.

**Status:** complete written identities and comparison; forest-root theorem and Brunn–Minkowski are credited external inputs. No Lean proof of these analytic identities is claimed. The source-level novelty comparison is with Brydges–Imbrie's zeroth-order limiting argument; no comprehensive literature novelty claim is made. Exact growth of E diam remains unresolved. The recurrence exposes a concrete remaining problem: control the average Minkowski excluded area and perimeter of two independent branched-polymer clusters, rather than bounding isolated path weights alone.
