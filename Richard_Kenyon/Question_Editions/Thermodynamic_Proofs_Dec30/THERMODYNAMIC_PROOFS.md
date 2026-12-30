# Effective thermodynamic partition functions for cubic dimers and planar trimers

## Scope and primary source

Kenyon, *Pavages aléatoires par dimères*, §8 (2001), [primary lecture](https://www.cmls.polytechnique.fr/xups/xups01.03.pdf#page=13), asks how to count dimer coverings on a lattice in three dimensions (K154), trimers on a lattice (K155), and monomer/dimer mixtures (K156). There is no explicit choice of trimer shape. The introduction (p. 92 of this preprint, PDF p. 2) says the statistical-mechanical goal is the asymptotic partition function as the system size grows. The previous portfolio manuscripts supply exact generic finite enumeration algorithms and hardness results, but not a certified thermodynamic limit.

The results below calculate the pressure, as a computable real with explicit uniform error, for nearest-neighbor dimers on the cubic lattice, both connected-trimer shapes on the square lattice, and bent-only trimers on the square lattice. The pressure determines the leading extensive term of the partition function. They do not produce a closed form like Kasteleyn's solution, address every possible periodic lattice or orientation subset, or settle the straight-only planar trimer model. In particular Ghosh, Dhar and Jacobsen, [Random trimer tilings](https://doi.org/10.1103/PhysRevE.75.011115) (2007), specifically study straight trimers and their nontrivial sectors; the repair certificates below make no claim for that restricted model. Prior computational entropy methods include Friedland and Peled, [Theory of computation of multidimensional entropy with an application to the monomer–dimer problem](https://doi.org/10.1016/j.aam.2004.08.005) (2005); see also [Validations of the Asymptotic Matching Conjectures](https://arxiv.org/abs/math/0603001) (2006). In particular their [Theorem 6.6](https://arxiv.org/abs/math/0402009) already gives convergent spectral upper/lower bounds for full three-dimensional dimer entropy, including an explicit O(1/n) gap by setting the stated offsets to zero; we do not claim first computability, first explicit rate, or that effective approximation of dimer or monomer–dimer entropy is itself historically new. Our point is the explicit direct constructive cubic-dimer cap and certified planar-trimer collar, extending the earlier finite-count manuscripts. The basic monomer–dimer block proof is standard and should be credited as such.

Throughout weights are translation-invariant, strictly positive, with dimer weights depending on the unoriented coordinate axis and trimer weights allowed to depend on any of the permitted orientations. Let W be the maximum of 1, all weights and all reciprocals. Logs are natural.

## K154: arbitrary positive orientation weights in every dimension d ≥ 2

For an L-sided cube Q in Z^d, a local dimer pattern assigns to each vertex one incident edge: if its edge stays in Q, the other endpoint must reciprocate; if it exits Q, there is an outward stub. Give internal edges their full weight and stubs the square root of their edge weight. Write F_L for the sum of these local pattern weights, computed by finite enumeration; equivalently choose a legal collection of stubs then count matchings on remaining sites. A site at a corner may have several candidate outward stubs but can choose at most one. The number of possible stub sets is at most 2^(2d L^(d−1)).

**Theorem.** Let Z_N^o and Z_N^p be the weighted perfect-matching sums on the ordinary and periodic N-sided cubes, for N even (periodic side N≥4 suffices). Both have the common pressure p = lim N^(−d) log Z_N, and for every L≥1,

    (log F_L − 2d L^(d−1) log 2)/L^d ≤ p ≤ log F_L/L^d.

The interval width is precisely 2d log 2/L. This is an explicit finite rule for any desired precision. Positive square roots and logarithms may be evaluated with outward numerical intervals; if input weights are rational, F_L is a sum of nonnegative algebraic terms. The unweighted integer case is immediate.

*Upper bound.* Partition an N-cube into disjoint full L-cubes, using k=floor(N/L) cubes along each direction, and use singleton blocks for all remaining vertices. The product of local weights of the induced patterns equals the exact weight of the original global perfect matching, since every crossing edge contributes its two square-root factors and internal edges their full factors. The restriction map is injective: its patterns record every edge of the matching. Ignoring compatibility between patterns gives Z_N≤ F_L^(k^d) F_1^(N^d−(kL)^d) in both boundary conventions. Divide by N^d and take limsup for fixed L.

*Lower bound: reflected blocks.* Group the local patterns by their complete stub set (edge direction included), and choose a class of total weight C_L≥F_L/2^(2d L^(d−1)). Arrange k^d L-cubes with k even, independently choosing a pattern from this class in each one and reflecting its coordinates in coordinate j if and only if its block index in direction j is odd. In each pair of neighboring cubes the outward stubs on the common face match exactly, because their normal reflections are opposite and tangential reflections agree. The resulting matching covers all core sites except that outward stubs on the outside boundary of the core must be continued. Their weight factors are independent of which pattern in the class was chosen. Reflections preserve the unoriented axis weights.

*Open boundary cap.* Put around the core a face collar of fixed even thickness D=2L+2. On each face, select any one tangential direction (possible because d≥2) and group the L-blocks in adjacent pairs along that axis. For every fixed choice of the other tangential coordinates, this gives a 2L-wide strip in the selected tangent and outward-normal coordinates. The exterior stubs in the strip are mirror symmetric: if a stub occurs at transverse x, it occurs at x'=2L−1−x. This follows directly from the reflection construction, including when the selected coordinate was reflected tangentially. Fill each such strip separately.

Use coordinates x=0,…,2L−1 and outward layer y=0,…,D−1. The boundary stub sites at layer 0 are already occupied by the crossing dimers from the core and form a mirror-symmetric hole set. Start with the vertical matching (0,1),(2,3),… in every column. Each hole deletes its first vertical edge, leaving its partner at row 1 unmatched. Hole pairs are nested across the center. In order from innermost pair to outermost, assign distinct odd heights h=3,5,…,2L+1. For pair (x,x') reserve the two shafts in columns x and x' at rows 1,…,h−2 and the two-row rectangle on columns x,…,x' at rows h−1,h. Tile each shaft's rows 1,…,h−3 vertically (even length), join its last site at h−2 vertically to row h−1; then tile the remaining sites on row h−1 horizontally, and tile the full row h horizontally. All row counts are even because x and x' have odd distance. This construction fills the two unmatched row-1 sites and changes only complete original baseline pairs (apart from these two unmatched sites). Supports of different pairs are disjoint: outer shafts are outside the inner rectangle's transverse interval, while outer caps are above all inner shafts. It is consequently a valid matching of the entire perforated strip. There are ≤L pairs, so the chosen h never exceeds D−1.

All face strips and different face slabs are disjoint; slab coordinates use core coordinates in the other axes. Remaining collar boxes have at least two coordinates outside the core, each of interval length D and therefore even; tile those boxes by straight dimers along such an axis. This caps every exterior stub, filling the entire (kL+2D)-cube. All additional edge weights and half-stub corrections are bounded below by W to minus a constant times the collar volume. The collar volume is O_L((kL)^(d−1)), and all dimensions are even. The core pattern tuple is still recovered by restriction, so

    Z_(kL+2D)^o ≥ C_L^(k^d) W^(−O_L((kL)^(d−1))).

For arbitrary large even N select the largest even k with kL+2D≤N. The gap is even and <2L. Place the just-constructed cube at a corner of the N-cube. The remainder partitions according to whether each coordinate is in this cube's interval or in the residual interval; each nonempty box has at least one even residual interval, hence tiles by straight dimers. Its volume and weight penalty remain O_L(N^(d−1)). Thus liminf N^(−d)log Z_N^o ≥ log C_L/L^d. Every open matching is also a periodic matching, so the same lower bound holds for Z_N^p. Together with upper bounds, limsup−liminf≤2d log2/L for every L, and the two pressures coincide. This proves the theorem, including d=3 in K154. No large-volume shape assumption beyond the usual growing cubes is hidden.

The executable script `dimer_cap.py` verifies the exact cap construction for all symmetric hole masks at small widths. The general proof above is geometric, not claimed fully Lean-formalized.

## K155: planar trimer collars

A trimer is any connected three-site subset of the square grid, i.e., a straight rod or an L-bend. In the mixed model all six translation classes of these shapes are allowed. In the bent-only model the four L orientations are allowed. A local pattern on an L×L square Q consists of disjoint permitted trimers each meeting Q, covering every site of Q. Each such pattern is finite; tiles themselves may protrude outside Q. These local patterns need not a priori be globally extendible.

**Collar theorem.** For the mixed model put H=7; for the bent-only model put H=6. If M=L+2H is divisible by 3, every local pattern on Q extends to a full trimer tiling of the concentric M×M square Q+. All existing tiles are preserved. The new tiles are taken from the same allowed model.

This is a uniform repair, not a probabilistic assertion. Its finite component has explicit witnesses in `trimer_frame_certificates.json`, checked independently by `check_certificates.py`. We also supply trust-zero Lean 4.37 finite checks of every recorded witness and the finite state coverage. The induction and geometric assembly below are mathematical proofs, not end-to-end Lean formalization.

*Reduction to four sides and corners.* Place the width-H annulus around Q, including four H×H corner squares and four strips H×L. Delete cells already occupied by the prescribed local pattern. On each side strip, a column perpendicular to Q has deleted cells only in its innermost two sites in the mixed model; if its second-innermost site is deleted, its innermost site is deleted as well. Indeed a connected triple reaching distance two outward from Q must use the intervening site in the same column. In the bent-only model no tile meeting Q can reach distance two outward, since that would require two collinear steps, so at most the innermost site is deleted. Thus the remaining side columns, measured from the outer boundary inwards, have height h in {5,6,7} in the mixed model, and {5,6} in the bent-only model. In each corner square the only possible deleted cell is the single corner nearest Q: any other cell has grid distance ≥3 from Q. The inner-corner deletion is encoded by hole=0 or 1.

*Side certificates.* For a side use column-major index i=Hy+x, where y=0,1 labels current and next tangential columns, x=0,…,H−1 labels the depth from the outer edge. A mask records occupied positions reserved by previously placed trimers in the current column. In the mixed model restrict all masks to the five common outer rows (32 masks); in the bent-only model allow all six rows (64 masks) internally, but require masks at side entrances/exits to lie in the common five rows. In the bent-only model also exclude entrance masks 19, 21, 22 (bit coding on five rows); these exclusions make the subsequent corner's complete transitions possible. Write Safe for all 32 masks in the mixed model and these 29 masks in the bent-only model.

For each permitted h and masks m,n, a witnessed transition m→n covers exactly the current column's available cells {0,…,h−1}\m and the prescribed cells n in the next column. Each selected tile touches the current column. The witnesses consist of disjoint connected triples (bent only for the second model); thus subsequent blocks never overlap. Invalid m outside current height are not included. Every transition obeys

    |n| ≡ |m|−h (mod 3).

There are 189 witnessed mixed transitions and 317 witnessed bent-only transitions, listed completely in the certificate in the sense that the adjacency tables list exactly those witnessed transitions. No absence-of-other-tiling claim is needed.

For each residue r=0,1,2 initialize the allowed input set to all Safe masks with cardinality congruent r. If S is a set of allowed current masks, its image under h is the union of all witnessed outgoing masks for m in S. The certificate lists a collection of 11 mixed or 16 bent-only sets of masks, contains all three initial sets, is closed under each permitted h-image, and every set contains some mask in the five common outer rows. This finite closure invariant is checked directly. It follows by induction on arbitrary L that every side sequence has a feasible witnessed path from some Safe input of any prescribed residue r to a five-row output mask whose residue is r−sum h. This statement does not require one input mask to handle every sequence; the path may depend on the actual side word.

*Corner certificates.* At each corner rotate coordinates so that entering stubs are along the right edge x=H−1,y=0,…,4, exit stubs along the adjacent outside row y=H,x=0,…,4, and the possible hole at (H−1,H−1). These edges meet only at the inner corner, which is excluded from all masks. Given incoming five-row mask m and any outgoing Safe mask n, the corner area to fill consists exactly of the H×H square minus the optional hole and m plus the n cells in the first column of the next side. The exact witnesses show it is tileable whenever

    H²−hole−|m|+|n| ≡ 0 (mod 3).

All 683 such triples (hole,m,n) in the mixed model, and all 617 in the bent-only model, are supplied and independently checked. The coordinate rotations around the annulus preserve the set of allowed shapes. Weights play no role in existence and may vary with orientation as stated.

*Assembly.* Choose a starting side and an arbitrary entrance residue r, say zero. Obtain a witnessed path from some actual Safe mask m0 using the side invariant. At the next corner compute the residue its output must have by the displayed congruence. Apply the next side invariant to that residue, yielding an actual Safe entrance mask; the corner witnesses join the preceding output to precisely this mask. Repeat through all four sides, joining the first three corners. The residue after the last corner must be r again, since the sum of side heights and corner areas equals the number of still empty annulus sites, divisible by three (Q+ has area divisible by three and all prescribed tiles have three sites). The last corner therefore joins the last side's actual output to m0. All pieces fill their disjoint assigned cells exactly by construction: the only cells reserved out of one piece occur in the entrance mask occupied by its immediate predecessor. Hence the glued annular repair is a tiling, proving the collar theorem.

### Consequence: exact effective pressure

Let P_L be the local-pattern sum weighted by `product_t w_t^(|t intersection Q|/3)`. This fractional convention ensures products multiply *exactly* when a global tiling is restricted to a partition into blocks. Each site has at most 18 choices for the trimer that contains it; therefore log counts grow at most L² log 18, and weights per-site lie between W^(−1/3) and W^(1/3).

Let Z_M be the weighted exact tiling sum on an M×M ordinary square. When M=L+2H is divisible by 3, inject local patterns into full tilings of Q+ by choosing a deterministic collar repair. The selected full tiling recovers its input pattern by keeping precisely tiles meeting Q. Its weight relative to the local pattern is a product of one-third powers, one for every additional site in Q+\Q. Consequently

    P_L ≤ W^((M²−L²)/3) Z_M.

Partition a large square into L×L blocks and singleton residual sites. Restrictions determine the original configuration, and the product of fractional local weights is its exact weight. Hence

    limsup_N (log Z_N)/N² ≤ log P_L/L².

The same upper bound holds for periodic squares: for fixed L and large N, local patterns identify all crossing trimers by their orientation and origin (periodic copies may be lifted on each local square), so the product and injectivity argument is unchanged.

For the lower bound choose M divisible by 3 in the mixed model, and M divisible by 6 in the bent-only model. Pack independent M×M tiled blocks in a large square and fill residual strips deterministically, obtaining liminf_N log Z_N/N² ≥ log Z_M/M² for ordinary and periodic square sequences with N divisible by 3 (in particular even admissible sequences). The mixed-model strips tile with straight trimers because each rectangle has at least one side divisible by 3. For bent-only, when N is divisible by 6 use 2×3 rectangles each tiled by two Ls. When N≡3 mod6, reserve a final residual width r=N−kM≥9 by taking k as large as possible subject to this, so r is odd divisible by three and bounded by M+9. The two residual strips kM×r have one side even and the other divisible by 3, and the r×r corner divides into one 9×9 square and residual rectangles with sides 6 or 9. These are tileable with Ls; a direct 9×9 witness is in `bent9.json`. The total penalty in weights lies in the residual O_M(N) sites. Every ordinary square tiling is also a periodic square tiling.

Write a_M=log Z_M/M². Combining upper and lower gives the following explicit pressure enclosure on all admissible square sequences, for each allowed L:

    a_M ≤ liminf ≤ limsup ≤ (M/L)² a_M + ((M²−L²)/(3L²)) log W.

The difference between the first and last terms is

    ((M²−L²)/L²) (a_M + (log W)/3)
      ≤ ((M²−L²)/L²) (log 18 + (2/3)log W).

This tends to zero at rate O(1/L) because H is fixed. Thus the limiting pressure p exists, is the same for ordinary and periodic squares, and the exact finite enumeration Z_M gives a rigorous arbitrarily fine enclosure. In the unweighted case the interval simplifies to a_M≤p≤(M/L)²a_M. A direct finite algorithm for Z_M is already in the K155 manuscript. This result strengthens it to an asymptotic rule, but does not claim a closed-form expression or cover the linear-only trimer case.

## K156: standard pressure approximation for the monomer–dimer model

For completeness, with monomer activity u>0 and coordinate-dimer activities v_i≥0 in Z^d, factor u per site and write t_i=v_i/u². Let Z_L be the sum over ordinary matchings of the L-cube with edge weight t_i (uncovered vertices contribute 1). This is an exact finite polynomial already computed by the manuscript. Put a_L=L^(−d) log Z_L.

A large cube can be partitioned into disjoint full L-cubes and leftover singleton vertices. Products of independent matching choices fill these blocks with all other vertices monomers, giving liminf ≥ a_L. Conversely delete every matching edge crossing between blocks; the resulting independent matchings and the subset of removed edges determine the original matching injectively. Allow arbitrary subsets of all crossing edges to bound the lost factor by product (1+t_i) over crossing edges. The number of regular seams in each axis divided by volume tends to 1/L; remaining edges within or touching leftover vertices are O_L(N^(d−1)). Hence

    log u + a_L ≤ p ≤ log u + a_L + (1/L) ∑_i log(1+t_i).

The ordinary and periodic box sequences have the same pressure by this argument. It is a uniform effective finite approximation for all nonnegative dimer activities and positive monomer activity. This is standard subadditivity/near-superadditivity and not an original priority claim. For zero monomer activity on the cubic lattice, the K154 cap proof covers exactly the perfect matching case. For broader arbitrary periodic-lattice or closed-form statistical formulas, no claim is made.

A more explicit known exact representation for the ordinary unweighted edges at any common activity t≥0 is Abért–Csikvári–Hubai, [Matching measure, Benjamini–Schramm convergence, and the monomer-dimer free energy](https://arxiv.org/abs/1405.6740) (2014), Theorem 3.3 and their computation section. Let ρ be the matching spectral measure of the self-avoiding-walk rooted tree on Z^d, let A=4(2d−1), and write q=tA/(1+tA). Their result and the Heilmann–Lieb root bound give p(t)=½∫log(1+tx²)dρ(x), with |x|≤√A. Taylor expanding about 1+tA gives a completely explicit absolutely convergent representation

    p(t)=½ log(1+tA) − ½ ∑_{k≥1} (q^k/k) ∑_{j=0}^k (−1)^j C(k,j) μ_(2j)/A^j,

where μ_(2j) counts length-2j closed walks at the self-avoiding-walk tree root and is computable by a finite local tree enumeration. The tail after K terms is in [−q^(K+1)/(2(K+1)(1−q)),0] because the inner coefficient is ∫(1−x²/A)^k dρ between zero and one. This series is a direct corollary of their formula, not a claim of independently discovered free energy.

## Verification scope

The side/corner geometry is checked twice: the generator searches exact covers of small domains, and a separately written checker (no solver invocation) verifies each supplied triple set physically, its exact coverage, adjacency matrix, all residue-compatible corner keys, and closed reachable sets. Lean independently evaluates the exact integer and Boolean certificates under trust 0. The unbounded annular assembly and pressure argument are written proofs. No end-to-end Lean claim is made for these thermodynamic theorems.
