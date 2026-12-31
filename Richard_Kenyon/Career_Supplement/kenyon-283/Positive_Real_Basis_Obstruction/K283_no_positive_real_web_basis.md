# Stronger K283 theorem: no positive real-coefficient basis of genuine planar webs in rank n≥4

This strengthens K283_no_positive_integral_disk_web_basis.md. Retain its six alternating boundary slots, normalized boundary count arrays, common sign (FLL Lemma 5.4 with the fixed all-black claw embedding), six-dimensional count-coordinate space, five noncrossing pairings P_i (A=P0, B=P3), alternating hexagons W,W', six test words, and five zero witnesses. Those results have independent review. In particular put

    X = W − (n−3) A = W' − (n−3) B.

We now prove **no positive real scalar multiple of X is the count tensor of any genuine planar bipartite n-web**, with arbitrary graph size and multiplicities. Consequently there is no basis of genuine planar web tensors allowing all diagrams to have nonnegative REAL coefficients, even if arbitrary positive rescalings of the basis diagrams are allowed. By the all-black alternating-face/Hall-bridge transfer in the previous note, the same holds for every all-black fundamental boundary space with nd slots, n≥4, d≥3. This remains a no-go for positive single-web BASES, not for signed bases or arbitrary overcomplete spanning families, and not automatically for the closed-surface trace question.

## 1. Support of X

From the missing-pair transition rule of the previous note, if the three thick-edge adjacent boundary pairs all have equal colors (A(c)=1), then W(c)=n−s where s is the number of distinct colors on those three pairs. Thus X(c)=3−s. Otherwise one unequal pair forces a thin-edge color and the cyclic transition determines every thin-edge color, so W(c) is 0 or 1 independent of n once the prescribed colors are present. In either case X(c) agrees with the rank-three unit-edge hexagon coloring count on the same boundary word. Any nonzero count word is balanced between its three black and three white slots for each color, so uses at most three distinct colors. This description is valid for all n≥4. It also shows X≥0.

Suppose a mixed web G has C_G=qX with q>0. Claw-embed its three white boundary leaves into three groups of n−1 adjacent black leaves, using exactly one new white internal claw vertex for each group. Call the enlarged graph G+. It has 3n black singleton boundary leaves. For a fixed color 0 (other colors are interchangeable), its matching visits three boundary leaves. Collapse each claw group to its original odd-indexed slot, since a matching contains at most one leaf of that group. The collapsed three-element subset records exactly the original even slots whose color is 0 together with original odd slots whose color is NOT 0. Every triple appearing in a proper coloring of G+ is therefore given by the support of X.

The possible triples are all 20 three-subsets of {0,...,5} EXCEPT

    012, 234, 045.

Here is a direct finite certificate: for each possible triple the following balanced word has positive X, as checked by the rank-three transition rule. Because the other two colors can be relabeled, checking the three-color words suffices; the script verify_X_ray_support.py independently enumerates all 3^6 words and verifies that precisely these triples occur.

    013 : 011110     014 : 011000     015 : 011022
    023 : 000110     024 : 000000     025 : 000011
    034 : 001100     035 : 001111     123 : 110220
    124 : 110000     125 : 110011     134 : 111100
    135 : 111111     145 : 111001     235 : 100111
    245 : 100001     345 : 102102.

In particular **every pair of distinct collapsed positions occurs in an allowable triple**. For a claw position, any choice of a specific leaf within the group can be made: its other distinct boundary colors may be permuted among the leaves without affecting the old missing color or the possibility of a coloring. This uses the explicit claw graph, not a topological claim about arbitrary groups.

Every matching of G+ saturating all interior vertices occurs as a color of some proper coloring: subtract its edge copies from the multiplicity multigraph, then apply König's edge-coloring theorem with n−1 colors to the bipartite remainder. Conversely every color matching saturates interiors. Thus the support just computed controls the possible boundary subsets of ALL such matchings, not only those in a chosen decomposition.

## 2. Three tight Hall regions

Use indices modulo 6. Let S_1 be the boundary leaves at collapsed positions 0,1,2 (two black singletons and one n−1 claw group), S_2 those at 2,3,4, and S_3 those at 4,5,0. Each has n+1 boundary leaves. Each pair of these sets intersects in exactly one original black singleton, their triple intersection is empty, and their union is all 3n boundary leaves. Let B_int be the interior black vertices, and W_int the interior white vertices of G+.

By the forbidden triple support, a matching saturating all interior vertices occupies at most two leaves of S_i; it cannot occupy two claw leaves, since a claw has one internal vertex, so occupying three would realize the forbidden collapsed triple. Some matching occupies two leaves of S_i because every pair of distinct collapsed positions is feasible. The maximum matching cardinality in the induced black set B_int∪S_i is exactly |B_int|+2: start with a matching saturating B_int and augment within this black set, preserving matched black vertices; any matching saturating B_int and ≥3 S_i leaves could then augment in the full graph from uncovered white vertices until all whites are matched, preserving all matched black vertices, contradicting the support. This is exactly the augmenting argument in the previous Hall lemma.

Hall deficiency therefore gives U_i=T_i∪S'_i⊂B_int∪S_i with T_i internal and S'_i⊂S_i such that

    |T_i|+|S'_i|−|N(U_i)| = (n+1)−2 = n−1.

For any black subset U let b(U) be its number of boundary leaves and h(U)=|N(U)|−|U∩B_int|. The multiplicity capacity inequality n|U∩B_int|+b(U)≤n|N(U)| gives h(U)≥ceil(b(U)/n). For the deficiency witness we obtain b(U_i)−ceil(b(U_i)/n)≥n−1. Since b(U_i)≤n+1, the only possibilities are b=n or n+1. If b=n, then h=1 and S'_i has rank at most one in matchings saturating B_int: each such matching sends every T_i vertex into N(U_i), leaving at most one neighbor for S'_i. But S'_i consists of all but one leaf of S_i and contains leaves at two distinct collapsed positions. Every such pair is feasible, contradiction. Therefore b=n+1, so S'_i=S_i and h(U_i)=2.

Write V_i=N(U_i). The cut of the region U_i∪V_i has exactly n−1 total multiplicity, all on edges from black outside U_i to white inside V_i, since no black in U_i has neighbors outside V_i. This follows by subtracting incident capacity:

    n|V_i| − [n|T_i|+(n+1)] = 2n−(n+1)=n−1.

The white claw for any group j≠i cannot belong to V_i. If it did, its omitted n−1 adjacent leaves (all outside U_i) would consume this entire cut capacity. Adding those omitted leaves to the region makes a union of isolated graph components with exactly 2n boundary leaves. Its complement has exactly n boundary leaves (the third claw group and remaining original black singleton), all in one connected component because each component with black boundary leaves must have a multiple of n leaves by weighted degree balance. Any matching saturating interiors uses exactly one boundary leaf in this complementary component, but support allows a matching occupying both distinct collapsed positions there. Contradiction. Thus every claw vertex is in exactly its OWN V_i, because its own leaves guarantee membership there and every other V_j is excluded.

## 3. Membership partition and the two possible excesses

For each black vertex, classify it by its subset of memberships in U_1,U_2,U_3; classify each white vertex by memberships in V_1,V_2,V_3. On every edge the black membership subset is contained in the white membership subset (since V_i=N(U_i)). Thus edges between different membership classes can only go upwards in subset inclusion from black to white.

All black boundary leaves of a claw group have singleton membership {i}, and each original black singleton has a two-element membership {i,j} corresponding to the two adjacent intervals; no boundary leaf has empty or triple membership.

The function h(U) is submodular on black subsets: N(U∪U')=N(U)∪N(U'), N(U∩U')⊂N(U)∩N(U'), and the internal-black cardinality term is modular. For i≠j, b(U_i∩U_j)=1 and b(U_i∪U_j)=2n+1. Capacity and submodularity imply

    1+3 ≤ h(U_i∩U_j)+h(U_i∪U_j) ≤ h(U_i)+h(U_j)=4.

Therefore equality holds, h(U_i∩U_j)=1 and h(U_i∪U_j)=3, and equality of neighborhood cardinalities also gives N(U_i∩U_j)=V_i∩V_j.

For each membership class R⊂{1,2,3}, let d_R denote its number of white vertices minus its number of INTERNAL black vertices. Let t=d_{123}. Pair intersections have excess one, hence d_{ij}+t=1. Individual regions have excess two, hence d_i+d_{ij}+d_{ik}+t=2. Total excess over all classes is 3 (there are 3n black boundary leaves). Solving gives

    d_i=t     d_{ij}=1−t     d_{123}=t     d_empty=−t.

All edges out of black triple-class vertices meet triple-class whites, and the triple class has no boundary leaves; capacity gives t≥0. The union U_all contains all boundary leaves with h(U_all)=3+t, since its neighborhood is the union of the V_i. The intersection (U_i∪U_j)∩U_k contains the two original black singletons shared with the other regions, so its h is at least 1. Submodularity yields

    (3+t)+1 ≤ h(U_all)+h((U_i∪U_j)∩U_k)
             ≤ h(U_i∪U_j)+h(U_k)=3+2=5.

Thus t is an integer in {0,1}.

For any induced component or any membership class with b black boundary leaves and excess d, let incoming capacity I be the multiplicity from outside black to inside white, and outgoing O that from inside black to outside white. Weighted degree balance gives I−O=nd−b. Edges may only travel from smaller membership to larger membership, so empty-class has no incoming, triple-class no outgoing; singleton may receive only from empty, pair may send only to triple. This exact capacity accounting will be used twice.

## 4. Case t=1 impossible by planar alternating connectivity

If t=1, the empty class has no boundary, d=-1 and total outgoing n, incoming zero. In each connected component of the induced empty class the outgoing capacity is a nonnegative multiple of n, by balance. Hence there is a UNIQUE component C_empty sending all n units to larger classes; other components have no external edges. Similarly the triple class has d=1, no boundary, and a UNIQUE component C_triple receiving all n units from smaller classes.

Each singleton class has its n−1 group leaves, d=1, and net incoming I−O=1. Its boundary leaves belong to one connected component of the singleton class, because the group leaves and their explicit claw vertex all have exactly that membership, as shown in Section 2. Every other component is boundary-free, so its net incoming is an integer multiple of n. No such boundary-free component in any singleton class can have strictly positive net incoming: it would require ≥n incoming units from empty class and consume its entire outgoing capacity, whereas each of the other two singleton classes has net incoming 1 and requires at least one incoming unit from that same empty class. Therefore all the boundary-free components of a singleton class have net incoming ≤0. Its component containing the boundary group has net incoming ≥1. It receives an edge from C_empty. Thus the union of C_empty, all three singleton boundary components and one connecting edge for each is connected.

Each pair class contains its sole original black singleton boundary leaf, d=0, and net incoming I−O=-1. Its component containing the boundary leaf is unique. Every other component is boundary-free, and net outgoing is a multiple of n. No such boundary-free component can have strictly positive net outgoing, since it would send ≥n units to triple class and consume its entire incoming capacity, whereas each of the other two pair classes must send at least one unit. Consequently each boundary-containing pair component has net outgoing at least 1 and sends an edge to C_triple. The union of C_triple, all three pair boundary components and one connecting edge for each is connected.

These two connected subgraphs have disjoint vertex membership classes (empty/singleton versus triple/pair). Their connecting edges also have no common endpoints, and by planarity no crossings. But their boundary contacts alternate: the first reaches all three claw groups, the second reaches all three original black singleton slots. In a disk, two disjoint connected subgraphs cannot join alternating boundary points. For instance choose two alternating contacts from each, extract disjoint connecting paths from the two connected graphs, and use the Jordan arc separation of the disk; paths along the boundary can be slightly pushed inward while staying disjoint. This is a contradiction. Hence t=1 is impossible.

## 5. Case t=0 reduces to a generalized hexagon

Now t=0. The empty and triple classes have no boundary and excess zero, so by the one-way membership edges and balance they have no cut edges and consist entirely of detached components. Every remaining cross-class edge goes from a singleton class i to a pair class containing i.

A singleton class has n−1 black group leaves and excess0. It has no incoming edges (empty detached), hence sends exactly n−1 total multiplicity. A boundary-free component of that induced class cannot send any positive capacity: it would be a positive multiple of n, exceeding the class total n−1. Such components are thus detached. The unique component containing all group leaves (again joined by their claw vertex) sends the entire n−1 units. A pair class has one original black leaf and excess1, has no outgoing edges (triple detached), and receives exactly n−1 total multiplicity; its boundary-free components analogously receive zero and are detached. Its component containing the leaf receives all n−1.

We have six relevant components, in incidence adjacency of a hexagon: singleton i can send edges only to the two pair classes containing i. Each pair class receives from its two corresponding singleton classes. Their boundary order is alternating around the disk.

Remove each explicit group claw vertex and its n−1 leaves, replacing the claw's old edge by one white singleton boundary leaf (this returns to the original mixed graph G). This removal takes place within its own singleton class. The old black endpoint of that edge is also in the singleton class: its membership is contained in the claw vertex's singleton membership; if empty, the edge would leave the detached empty class, impossible. The old endpoint is not an original black singleton (whose membership is a pair). The claw vertex has degree n counting n−1 leaves plus this one edge, so removing it and its attached leaves does not disconnect the remaining region, except for the hypothetical empty case impossible with n−1 outgoing cut capacity. Regard cut edges between the six regions as open legs on each region; on their singleton (black endpoint) side these are white boundary vertices with their original multiplicities, and on their pair (white endpoint) side black boundary vertices. Thus:

* each singleton region has exclusively white boundary vertices: one old white singleton and outgoing open-leg multiplicities totaling n−1;
* each pair region has exclusively black boundary vertices: one original black singleton and incoming open-leg multiplicities totaling n−1.

Each region therefore has total boundary multiplicity n, all of the same bipartition. For any proper coloring, per-color incidence balance in this region forces each color to appear on exactly ONE boundary leg (counted as membership in an exterior-power subset). Indeed every internal vertex has one copy of each color; difference of internal black and white counts equals ±1 because n boundary multiplicity is all on one side. So the assigned boundary color subsets form a partition of [n] with the given ordered leg sizes. Conversely the number of proper colorings for any such ordered partition is a fixed positive integer independent of the partition: all partitions with the same leg sizes are related by a global permutation of [n], and there exists at least one feasible assignment by restricting an existing coloring of G. This reasoning is purely about counting; the region can have any number of interior cycles.

Thus each region can be collapsed to one appropriately colored n-valent star without changing the global boundary tensor except for a constant positive integer factor (multiply the six region coloring constants). Detached closed components contribute further positive integer constants, since G is nonzero. For each pair of adjacent star regions, merge all parallel connecting edges into one edge of multiplicity the sum of theirs, omitting zero sums. A color subset on this merged edge splits into ordered subsets of the original leg sizes in exactly the multinomial number, independent of the subset labels. This yields another constant positive factor. Consequently G's mixed count tensor is a positive scalar multiple of the count tensor of an alternating hexagon with six external singleton edges and two alternating internal multiplicities p,q≥0, p+q=n−1 (the latter follows from every star's degree sum). This factorization covers arbitrary original graph sizes and does not presuppose the hexagon shape.

If p or q is zero, the graph is a union of three paths between adjacent boundary pairs and its crossing test count is zero, inconsistent with q_scalar X. Otherwise p,q>0. At the distinct-color A test word, if the p-edges connect equal boundary pairs, the q-edge color subsets must all coincide and avoid the three distinct boundary colors: at each joined equal pair, its p-edge subset is the complement of the q-edge subset and the boundary color, so the q-subsets immediately before and after agree. Conversely every common q-element subset avoiding those colors determines a coloring. Therefore the count at that word is exactly binom(n−3,q) (interpreted as zero if q>n−3). At the B test word it is binom(n−3,p). At least one is strictly positive, because p+q=n−1 and n≥4 imply min(p,q)≤n−3. But X vanishes at both A and B words. Contradiction.

This completes the no-positive-scalar-X theorem.

## 6. Consequences for arbitrary positive coefficients

The basis-rigidity argument of the preceding note uses integer coefficients only to fix ray normalizations and then eliminate X via its count two. With the new scalar-ray impossibility, those normalization restrictions disappear.

For a positive real-coefficient geometric basis in the six-slot mixed sector, each of the five exposed pairing rays must occur; rescale its representative to P_i for the argument. Let Y be the sixth genuine web ray. Since its crossing count q>0 and W,W' both have crossing count 1, the coefficients of Y in both expansions are 1/q. Subtract the expansions, compare the independent pairing coordinates, and use the same five zero witnesses: these force Y/q=X. This is impossible by the theorem above, regardless of the value of q. Any overall positive rescaling of the basis diagrams preserves this contradiction. Thus no positive real-coefficient single-web basis exists.

For the all-black nd boundary type, n≥4,d≥3, use the alternating-face/Hall-bridge transfer of the previous note. Positivity of expansion is sufficient (integers not needed) to force appearing basis tensors to lie in the alternating face; its six restricted tensors are positive integer multiples of genuine mixed web count tensors. The normalization-independent mixed ray obstruction now excludes them. Hence no positive real-coefficient basis of genuine planar web tensors in any of these all-black rectangular multilinear spaces exists, even allowing arbitrary positive rescalings of basis diagrams.

## Scope and verification

The key support input here is finite and exact, verified by verify_X_ray_support.py; all Hall and connectivity arguments are general theorems independent of graph size. Standard matching and edge-coloring theorems, FLL sign coherence (previous note), and Jordan planar separation are the external inputs. No end-to-end Lean proof or absolute novelty claim is made. This extends beyond the known signed benzene relation by excluding every positive basis choice and every positive normalization of genuine planar diagrams, not merely one preferred basis.

Signed bases are not excluded; known signed hourglass reductions remain valid. A positive basis of abstract invariants not individually represented by genuine webs, or a positive overcomplete spanning family, is not excluded. Likewise a closed-surface trace basis need not restrict to a disk boundary-tensor basis if global reductions cross the cut; the original DKS geometric reduction question is only answered negatively for the stronger universal positive local-basis interpretation with arbitrary boundary/exterior tensors.

## Corollary: a missing extreme ray of the positive invariant cone

In the six-dimensional mixed count-coordinate space, the cone of all coordinatewise nonnegative invariant arrays is exactly the simplicial cone generated by P0,...,P4 and X. These six arrays are independent (replace W by X in the earlier coordinate basis) and nonnegative. Each of the five zero-witness words in the earlier proof evaluates to 1 on exactly its own P_i and to zero on every other P_j and on X; the crossing test word evaluates to 1 on X and zero on all P_j. (The five Kronecker rows follow immediately from the explicit pair lists.) Hence for any invariant vector nonnegative on every boundary word, all six coefficients in this basis are nonnegative. The converse follows from nonnegative entries. In particular X generates an extreme ray of this full positive invariant cone. No nonzero vector in that ray is a genuine web count, by the theorem proved above. Even a nonnegative sum of genuine web counts cannot equal X: in a simplicial cone, a sum on one extreme ray requires each nonzero summand to lie on the same ray. This reinforces that the obstruction is geometric, while an abstract positive invariant basis using X does exist.
