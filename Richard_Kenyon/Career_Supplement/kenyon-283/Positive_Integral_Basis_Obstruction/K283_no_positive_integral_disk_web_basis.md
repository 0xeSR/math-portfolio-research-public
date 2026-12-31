# No positive integral geometric web basis in any rank n≥4: six alternating boundary slots

## Main theorem and exact scope

Fix n≥4. Consider finite planar bipartite webs drawn without crossings in a disk, with six degree-one boundary vertices numbered 0,...,5 cyclically, alternating black and white, all boundary edges of multiplicity 1. Internal edges carry positive integer multiplicities; at each internal vertex the sum is n. The normalized tensor of each web is its usual exterior-power invariant, with the overall sign chosen according to the planar boundary-color count convention below. Arbitrary graph size, arbitrary multiplicities, multiple edges, arbitrary disk embeddings and disconnected components are allowed.

**Theorem.** There is no basis of this invariant space consisting of genuine such planar web tensors in their standard unrescaled color-count normalization, such that every planar web tensor is a nonnegative INTEGER linear combination of basis tensors.

Thus this natural unrestricted analogue of the positive integral SL2/SL3 reduction-to-geometric-basis principle is false in every rank n≥4, already for a fixed six-slot mixed boundary type. It is not a finite search over diagram sizes or a restriction to one chosen graph. It allows replacing input graphs by entirely different planar graphs of arbitrarily large size. It excludes positive integral basis reduction of the whole diagram category, not merely the currently known top-hourglass basis.

The result does NOT rule out a signed web basis, a non-basis positive spanning set, arbitrary rational rescalings or coefficients, nonplanar/crossing diagrams, or a positive basis in another boundary type or only for closed-surface trace functions. The original DKS §5 broad question does not explicitly require this full mixed-boundary positive integral basis property; thus this is a negative answer to a precise natural strengthening, not a full disposition of all original geometric reduction variants.

## Common sign normalization and dimension

A proper coloring assigns each edge a subset of [n] of cardinality equal to its multiplicity, and assigns disjoint subsets partitioning [n] at each internal vertex. For a boundary word c=(c_0,...,c_5)∈[n]^6 let C_G(c) count proper colorings of a disk web G with those boundary singleton colors.

We use the fact that **these nonnegative count vectors are a common linear coordinate form of normalized web tensors**, not unrelated choices of signs at each coordinate. Here is a reduction of the mixed boundary statement to the published sign coherence lemma of Fraser–Lam–Le, *From dimers to webs*, arXiv:1705.09424, Lemma 5.4, equation (5.5). It says that in their all-black boundary convention, a tagged web's evaluation at a boundary tensor E_S is sign(S)·sign(W,O) times its nonnegative count of consistent labelings. The first sign depends only on the boundary labels, the second only on the diagram and its tagging.

Replace each of the three white boundary vertices of G by a white internal claw vertex: retain its old singleton edge and attach n−1 new black boundary singleton leaves in a fixed order near the original boundary site. This preserves planarity, and produces an all-black disk web with 3n boundary singleton slots. For each original boundary word c, prescribe the old colors at the three original black slots. At each new group of n−1 leaves prescribe the complementary n−1 colors to its old white color c_j, in increasing order. Assignments on the enlarged graph correspond bijectively to assignments on the original graph: the claw forces exactly the old missing boundary color. Thus the enlarged normalized color count at this prescribed all-black word is exactly C_G(c).

Algebraically the claw is the fixed determinant map V^{⊗(n−1)}→V*, given by (v_1,...,v_{n−1}) ↦ [v↦det(v_1,...,v_{n−1},v)], up to an immaterial consistent ordering sign. On the prescribed complementary basis vectors it yields the corresponding dual singleton basis vector with a sign depending only on c_j and the fixed ordering, not on G. Composing the mixed-boundary invariant with these three fixed maps is a linear injection into the all-black invariant space (the maps onto V* are surjective). Apply the FLL sign-coherence formula to the enlarged graph. After choosing one overall sign for each diagram's tensor, its count vector is its array of mixed-boundary evaluation coordinates multiplied by one fixed coordinate sign pattern depending only on c. The FLL boundary sign is defined on balanced words; when the mixed word is unbalanced (the multiset of colors on black slots differs from white slots), both the count and invariant evaluation are zero by color incidence or diagonal SL_n weight, and we may assign any common sign there. This holds for every planar diagram, including disconnected and arbitrary large graphs. No diagram-dependent boundary sign patterns are allowed. Therefore it is valid to do invariant linear algebra directly with C_G in the space of boundary count arrays. Counts are integers in the standard exterior-power/consistent-labeling normalization.

The mixed invariant space is naturally End_{SL_n}(V^{⊗3}), where V=C^n. By the first fundamental theorem for vector/covector invariants (equivalently Schur–Weyl duality), its dimension is 3!=6 for n≥3: the six permutation contractions span and are independent by evaluation on three distinct coordinate vectors. GL_n and SL_n invariants agree here because there are equally many vector and dual factors. In particular the count vectors of all disk webs belong to a single six-dimensional real coordinate subspace. Below six explicit planar tensors are shown independent, so their span is the full space.

## The seven explicit planar diagrams and the benzene relation

Five diagrams are the noncrossing pairings of the six boundary slots. Each pairs opposite black/white colors, by alternating boundary types. Write P_0,...,P_4 for their count arrays, listed in the following order. An entry P_i(c) equals 1 if each paired position has equal color, and 0 otherwise.

    P0 = A : (0,1),(2,3),(4,5)
    P1     : (0,1),(2,5),(4,3)
    P2     : (0,3),(2,1),(4,5)
    P3 = B : (0,5),(2,1),(4,3)
    P4     : (0,5),(2,3),(4,1)

The sixth (crossing) permutation pairing is (0,3),(2,5),(4,1); it is used only to specify a boundary test word, not as a planar basis diagram.

The two further genuine planar diagrams W,W' consist of a hexagon of six internal vertices (alternating bipartition) and one singleton boundary edge at every internal vertex. Around the hexagon, W has alternating multiplicities n−2 and 1, with thick edges (0,1),(2,3),(4,5); W' has them shifted one step cyclically. Every internal vertex has incident sum (n−2)+1+1=n.

There is an elementary formula for the counts of W on any boundary color word c. Let x_j be the thin-edge color immediately before the thick pair (2j,2j+1), j modulo 3. The thin edge immediately after the pair has color x_{j+1}. The two missing colors on the thick edge, seen from its two ends, must agree; equivalently

    x_j ≠ c_{2j},
    x_{j+1} ≠ c_{2j+1},
    {x_j,c_{2j}} = {x_{j+1},c_{2j+1}}.

If the two boundary colors are equal, this forces x_j=x_{j+1} different from that common color. If the boundary colors differ, it forces x_j=c_{2j+1} and x_{j+1}=c_{2j}. Every compatible cyclic triple x uniquely colors all thick edges by the complements of the indicated pairs, and every coloring arises this way. W' is the same count formula applied to the cyclic left shift of c.

For words using three distinct colors 0,1,2 at the even slots in order, each permutation at the odd slots tests one contraction. The complete table is:

    c                          pairing     W     W'
    (0,0,1,1,2,2)              P0         n−3    0
    (0,0,1,2,2,1)              P1          1     1
    (0,1,1,0,2,2)              P2          1     1
    (0,1,1,2,2,0)              P3          0    n−3
    (0,2,1,1,2,0)              P4          1     1
    (0,2,1,0,2,1)              crossing    1     1

Every pairing column P_i has exactly its own 1 in this table and zero in all other rows. The table follows directly from the three missing-pair constraints above: on the first row with three equal pairs, the common thin color can be any color not among 0,1,2, giving n−3; all unequal forced transitions give the other rows. Thus P0,...,P4,W are independent by the six-row triangular evaluation matrix (crossing row detects W alone); dimension six implies they form a coordinate basis.

The same table then proves the exact tensor identity

    W−W' = (n−3)(A−B).

Indeed both sides agree at all six evaluation words, which are coordinates on this space. For n=4 this is the known signed benzene relation, e.g. Gaetz–Pechenik–Pfannerer–Striker–Swanson, *Rotation-invariant web bases from hourglass plabic graphs*, arXiv:2306.12501, Fig.45 and Algorithm 7.1 step (5), but the elementary coloring computation also handles every n≥4. That paper establishes a **signed** reduction to its chosen SL4 basis; the minus sign for one basis expansion does not by itself exclude all other geometric basis choices. We now exclude every alternative positive integral basis in this boundary type.

## Basis rigidity

Suppose there is a basis of six normalized genuine planar-web count tensors Q_1,...,Q_6 with every planar web count array a nonnegative integer linear combination of these. All Q_j have nonnegative integer boundary entries.

First show each P_i must itself occur as one of the six basis tensors. Write its nonnegative integer expansion. At the crossing test word in the table P_i evaluates to zero, so every Q_j appearing with positive coefficient also has crossing evaluation zero. In the coordinate basis P0,...,P4,W, that says the W coefficient is zero. Such a Q_j is in the span of the five P's, and its remaining five coefficients are its evaluations at the five distinct-color pairing test words; in particular they are nonnegative integers. For each other pairing word P_l evaluates to zero if l≠i, so all coefficients of that Q_j except P_i must be zero. Thus every Q_j appearing is a nonnegative integer multiple of P_i. The evaluation of the whole expansion at the P_i word is 1. Therefore one appearing Q_j is exactly P_i (coefficient 1), and no other nonzero tensor can appear. Repeat for each i. By linear independence the basis necessarily consists of all five P_i and a sixth genuine web count vector Y.

Now expand W and W' in this basis. At the crossing word their values are both 1, whereas every P_i has value zero. The coefficient of Y is a positive integer, and Y's value there is a positive integer. Their product 1 forces both to be 1, in both expansions. Thus

    W  = Y + Σ_i u_i P_i,
    W' = Y + Σ_i v_i P_i,

with u_i,v_i nonnegative integers. Subtract and compare the independent pairing columns using the already proved benzene relation. We obtain u_0−v_0=n−3, u_3−v_3=−(n−3), and u_i=v_i otherwise. In particular, with w_i≥0,

    Y = X − Σ_i w_i P_i,
    X = W−(n−3)P0 = W'−(n−3)P3.

The following five explicit witness words, allowing repeated colors, have X(c)=0 but P_i(c)=1 for the corresponding i:

    i=0 : (0,0,1,1,2,2)
    i=1 : (0,0,1,0,0,1)
    i=2 : (0,1,1,0,1,1)
    i=3 : (0,1,1,2,2,0)
    i=4 : (0,1,0,0,1,0).

For i=0,3 this follows from the preceding distinct-color table. For i=1,2,4 the missing-pair transitions are inconsistent (W=0), and P0 evaluated at these words is zero. In such a witness, nonnegativity of Y and of all pairing counts gives 0≤Y(c)=−Σ_j w_jP_j(c)≤−w_i. Hence w_i=0 for each i. Therefore the only possible sixth tensor is precisely X.

Observe two values of X:

    X(0,2,1,0,2,1) = 1
    X(0,0,0,0,0,0) = (n−1)−(n−3)=2.

The second equality uses that all equal boundary colors in W leave a single common thin-edge color chosen from n−1 others.

## Genuine-web impossibility of X, no graph-size bound

Assume for contradiction X=C_G for some genuine finite planar bipartite web G of this boundary type. Consider the exactly two proper colorings of G with all six boundary colors equal to 0. The full symmetric group S_{n−1} permuting the other colors preserves this boundary assignment and acts on these colorings.

If a coloring is not globally fixed by this action, then at least one edge label has a nonempty proper subset of the n−1 other colors. Indeed if every edge includes either all or none of those colors, every permutation fixes it. For a nonempty proper subset of size s, transitivity on s-element subsets shows the orbit of the whole coloring has size at least binom(n−1,s)≥n−1≥3 (distinct images of this edge's label give distinct colorings). But the entire set contains only two colorings. Therefore each coloring is fixed; in particular there exists one fixed coloring.

In a fixed coloring every edge label is one of the four subsets ∅, {0}, [n]∖{0}, [n]. The empty label cannot occur on an edge of positive multiplicity. At each internal vertex the edge labels are disjoint and cover [n]. Hence either one incident edge has label [n], with multiplicity n, or exactly two incident edges have labels {0} and [n]∖{0}, with multiplicities 1 and n−1. This is a structural statement about the underlying graph G itself, independent of which other boundary coloring is considered: every internal vertex has graph degree at most two (counting positive-multiplicity edges).

Consequently its connected components are paths between pairs of boundary vertices, closed cycles, or isolated n-edges between two internal vertices. A boundary component is a path because each of the six boundary vertices has degree one. Along each path the edge multiplicities alternate 1,n−1 at every internal vertex, starting and ending with multiplicity 1. Its length is odd, so the endpoint bipartition colors are opposite. Any proper coloring of such a path has the same singleton color at both endpoints, with successive edge subsets forced to be complements, and it is uniquely determined by that common color. The components are embedded disjointly in a disk, so the three paired boundary endpoint pairs form one of the five noncrossing pairings. Every closed component contributes a nonnegative integer factor independent of boundary assignment. Thus C_G is an integer multiple of some P_i. All P_i are zero at the crossing test word, contrary to X's value 1 there. This contradiction completes the theorem.

The orbit argument uses the exact small count two, not a test on a bounded collection of graphs. It covers arbitrary extra internal vertices, components, and positive integral multiplicities. This is why the result is stronger than the negative coefficient for one selected hourglass basis.

## Prior art and limitations

Sources: FLL arXiv:1705.09424 Lemma 5.4 for the common boundary signs; Gaetz–Pechenik–Pfannerer–Striker–Swanson arXiv:2306.12501 Fig.45 and Thm 7.2 for their signed SL4 reduction (whose specific benzene relation is the n=4 identity); Douglas–Kenyon–Shi arXiv:2205.05139v1 §5 and §5.1 for the higher-rank geometric reduction outlook and the positive SL3 planar analogy.

The signed benzene identity itself is prior in rank four. Their known signed reduction and that relation do not, by themselves, rule out all other planar bases: a priori one might try replacing the non-top benzene by X or some other diagram. The new structural exclusion is the rigidity forcing X for any positive integral geometric basis and the all-same-color orbit argument showing no genuine planar graph realizes X. A targeted search found no statement of this broader no-go theorem in the cited papers; priority of the theorem has not been conclusively established, so describe it as a precise independently internally reviewed written result instead of a novelty-certified publication.

The integral coefficient condition is essential to this proof. If arbitrary nonnegative real or rational coefficients or arbitrary scalar normalization of basis diagrams are allowed, the same rigidity argument only forces the final ray to be proportional to X; the all-same count is then 2 times the proportionality constant, and the orbit-size argument does not exclude large positive integral multiples of X. Such possibilities are not ruled out here. However for an integral web-lattice basis with positive expansions, the coefficient restriction is inherent and the theorem applies exactly. Likewise if the auxiliary terms are formal signed combinations rather than actual single planar diagrams, X itself is an available coordinate vector, so the impossibility is genuinely geometric.

This is not a contradiction to known signed web bases, nor to positive canonical bases whose vectors may not each be a genuine single web in this standard normalization. It does not automatically transfer to the all-black larger boundary tensor space (a positive basis need not respect the claw subspace), or to closed-surface trace bases; any such transfer would need an additional argument. The original DKS question remains open in those broader senses.

## Reproducible exact verification

verify_no_positive_disk_basis.py checks every table, relation, zero witness and all-same formula using the missing-pair transition rule. It cross-checks the rank-four relation by direct subset enumeration on every one of 4^6 boundary words, and verifies the transition tables in ranks 4 through 20. The proof for every rank is the symbolic missing-pair argument and the dimension-six reasoning above; there is no reliance on finite rank testing for the mathematical conclusion.

## Stronger theorem: no positive integral basis in the usual all-black rectangular tensor spaces, every rank n≥4 and degree d≥3

The preliminary limitation above regarding an all-black transfer can be removed by a graph-theoretic Hall argument. We now prove:

**Theorem (all-black).** For every n≥4 and d≥3 there is no basis of the invariant tensor space with nd fundamental all-black degree-one boundary slots, consisting of genuine planar bipartite web tensors in standard unrescaled count normalization, such that every genuine planar web in that boundary type has a nonnegative integer expansion in the basis.

Equivalently, the positive integral geometric web-basis property fails in the standard rectangular (n by d) multilinear invariant spaces for every higher rank and every degree at least three, not just for alternating mixed boundary types. Diagram size and topology inside the disk remain unrestricted. This includes the usual all-black setting of FLL's boundary invariant framework. Signed bases and positive non-basis descriptions remain possible.

### Embedding the mixed space in the all-black space

Begin with the six mixed boundary slots in cyclic order. Replace each of its three white singleton boundary vertices by a white internal claw with n−1 new adjacent black singleton boundary leaves, as in the sign argument above. This gives 3n all-black slots. For d>3, append d−3 disjoint determinant stars, each a white internal vertex with n adjacent black singleton boundary leaves. The resulting boundary order is fixed once and for all. This operation is a linear injection from the six-dimensional mixed invariant space into the all-black invariant space: the three claw groups factor through ∧^(n−1)V≅V*, the appended stars through ∧^n V≅C, and the three ungrouped black singleton slots supply the three V factors. On count arrays, restriction to complementary ordered colors at each claw group and all distinct fixed colors at each determinant group recovers the original mixed count exactly, since each appended claw/star has one forced coloring for those boundary inputs.

Let E be the linear subspace of all-black invariant tensors vanishing at every basis-word input with a repeated color within any one specified claw or determinant group. The common FLL coordinate signs mean this is equally the vanishing subspace in count coordinates. We claim E is exactly the above six-dimensional embedded mixed space.

Indeed, let a multilinear SL_n-invariant tensor vanish when two entries in a fixed group equal the same coordinate vector and all other entries are coordinate vectors. By multilinearity, it vanishes for any other entries while that repeated pair equals the coordinate vector. Given a common nonzero vector v in the repeated pair, choose g∈SL_n sending v to the chosen coordinate vector; invariance gives vanishing with repeated v and arbitrary other vectors. (Repeated zero is automatic.) A multilinear form vanishing when two specified entries coincide is alternating in those positions, by polarization. Repeat for all pairs and all groups. Therefore it factors through the wedge of each whole group, and the above determinant identifications give precisely the mixed invariant space. Conversely every such factorization plainly vanishes on repeated group coordinates. This proves the claim.

At unbalanced all-black boundary words (each of n colors not appearing d times) both the invariant evaluation and the color count are automatically zero by SL_n diagonal weight invariance / vertex balance; arbitrary fixed coordinate signs there do not affect the argument.

Suppose a positive integral basis for all planar all-black web tensors existed. Every genuine claw-embedded mixed web lies in E and has count zero at each prohibited repeated-group word. In its expansion in the proposed basis, every appearing tensor has nonnegative counts and coefficient. Therefore all those appearing basis elements also vanish at every prohibited word, hence belong to E. Six independent embedded mixed diagrams (the five pairings and W) show that the subset of proposed basis elements in E spans E. Since a subset of a basis is independent, exactly six such basis elements occur. We will show each of these six genuine all-black diagrams, restricted to the mixed test words, is a positive integer multiple of a genuine mixed planar web count tensor. This is the key additional step; it is not a formal assertion that arbitrary positive bases respect claw subspaces.

### Hall lemma for an adjacent group with no color repetition

Let G be a genuine finite planar all-black n-web, with all boundary leaves black degree one and all internal vertices of weighted degree n. Its positive edge multiplicities can be expanded into parallel copies. Assume G admits at least one proper n-coloring. Let S be any specified group of m black singleton boundary leaves, with m=n−1 or n, such that in EVERY proper coloring of G the colors at those m leaves are distinct. (For the six basis diagrams in E this holds for every specified group, because their count entries at repeated words are zero.)

Denote the interior black vertices by B_int and the white vertices (all interior) by W_int. Work for now on the underlying bipartite graph ignoring edge multiplicity in matching existence.

1. No matching that saturates all interior black and white vertices can occupy two leaves of S. Otherwise remove the chosen edges (one copy of each) from the multiplicity graph. The maximum remaining degree is n−1 because every interior vertex lost one edge; boundary degrees are at most one. By König's line-coloring theorem the remaining bipartite multigraph decomposes into n−1 matchings. Together with the chosen matching this gives a proper n-coloring using the same color at two S leaves, contradiction.

2. In the bipartite graph restricted to black vertices B_int∪S, the maximum matching size is exactly |B_int|+1. The lower bound holds by selecting the color of any S leaf in an existing proper coloring; its matching saturates B_int and includes exactly one S leaf, and its restriction to those black vertices gives the bound. For an upper bound, start at a matching saturating B_int and augment it within the restricted graph. Each augmenting path from an unmatched black vertex to an unmatched white vertex preserves all previously matched black vertices. If a maximum matching had size ≥|B_int|+2, one could obtain one saturating B_int and using at least two S leaves. Now augment in the full graph from uncovered white vertices to unmatched black vertices until every white vertex is matched; this is possible because an existing color matching saturates all white vertices, and augmenting paths starting at white preserve all previously matched black vertices. The resulting matching saturates all interior vertices and uses two S leaves, contradicting step (1).

3. The standard Hall deficiency formula for the maximum matching size on B_int∪S therefore yields a subset U=T∪S' with T⊂B_int, S'⊂S, whose deficiency is

    |T|+|S'|−|N(U)| = m−1.

S' is nonempty, because B_int is matchable. Counting original edge multiplicities incident to U gives n|T|+|S'|; all their white neighbors have total available capacity n|N(U)|. Hence |N(U)|≥|T|+ceil(|S'|/n)=|T|+1. The deficiency is thus at most |S'|−1≤m−1. Equality forces S'=S and |N(U)|=|T|+1.

Put R=T∪S∪N(U). No edges from T∪S go to whites outside N(U) by definition. The exact total multiplicity of edges from whites N(U) to outside black vertices is

    n(|T|+1) − (n|T|+m) = n−m.

If m=n−1 there is exactly one crossing edge, of multiplicity 1. If m=n there are no crossing edges. Every closed component of this region has a number of black boundary leaves divisible by n, since summing weighted degrees over white and internal black vertices gives n(|W|−|B_int|)=#boundary leaves. Thus for m=n−1 all S leaves lie in the unique connected component of R containing the crossing edge; any other components of R have no boundary leaves and can be ignored. For m=n the group S lies in one detached connected component, since there are n group leaves total and each nonempty boundary component needs a multiple of n. This proves that every claw group is cut off by a SINGLE graph bridge into a region with exactly its own n−1 leaves, and every determinant group is already in a separate connected component with exactly its n leaves. This Hall conclusion does not require planarity; planarity is used next for the reduced geometry.

### Simultaneous planar removal and exact counting factor

The regions corresponding to the specified pairwise disjoint groups can be chosen pairwise disjoint. Determinant groups occupy detached components and cannot share a component with other groups. For two claw groups in the same original connected component, there is some boundary leaf outside their union: otherwise that connected component would have 2(n−1) leaves, not divisible by n for n≥4, contradicting the balance equation above. Root the connected component at such an outside leaf. The two bridge-side regions not containing this root are laminar (this is the elementary tree-of-bridge-components structure; overlapping such regions force one to contain the other). Since their nonempty boundary leaf sets are disjoint, neither contains the other. Hence the regions are disjoint. This pairwise argument suffices for all three claw groups. Nor can a crossing edge of one retained region terminate in another removable region: if two regions were connected solely by their crossing bridges, their union would be an entire connected component with 2(n−1) boundary leaves, again impossible.

Remove each determinant region entirely. Remove each claw region on the inside of its singleton bridge and replace it with one white singleton boundary leaf, connected to the original outside black endpoint. This is a genuine planar graph transformation: there is a path in the removed region from the bridge to one of its group's original adjacent boundary leaf locations; after removal draw the replacement edge along that path and smooth deleted vertices. The path meets no retained graph, and different removed regions are disjoint. The new boundary location lies in the original adjacent group, so the remaining three black singleton slots and the three new white singleton slots are alternating in the same cyclic order as before the embedding. Internal degrees in the remaining graph are unchanged. Denote the resulting genuine mixed web by H.

For each removed claw region, fix prescribed distinct ordered group colors and require the singleton bridge color at its white endpoint. Since |N(U)|=|T|+1, per-color incidence balance inside the region shows that each color appears exactly once among the n−1 group boundary leaves plus the one bridge edge: internal black contribution is |T| per color, white contribution |T|+1. Hence the bridge color is uniquely forced to be the missing group color. The number g_i of proper region colorings for these inputs is a positive integer independent of the ordered group colors, because global permutation of all n colors on that region bijects any two distinct group assignments, preserving the corresponding missing bridge color. Positivity follows from an existing coloring of G (which by hypothesis has no repeated group colors). The same reasoning for a detached determinant region gives a fixed positive integer number of region colorings for any prescribed distinct ordered n-tuple. Any closed components left outside can be retained in H.

For a mixed boundary word c, restrict the original all-black count vector to the complementary ordered assignments for the claw groups and fixed distinct assignments for determinant groups, as in the embedding. A coloring of H then extends independently to each removed region, and every coloring of G with that prescribed full boundary assignment restricts in exactly this way. Thus the restricted count tensor is

    R_G(c) = (∏_i g_i) C_H(c).

The factor is a positive INTEGER and independent of c. This is the promised conclusion for each of the six proposed all-black basis webs in E. In particular it is stronger than a mere rational exterior-power projection that might require dividing by factorials: the combinatorial bridge factor has no hidden denominators.

### Basis obstruction after restriction

Restriction to the mixed test words is a linear isomorphism from the alternating subspace E to the mixed six-dimensional count space (the group exterior-power factors are determined by their complementary basis evaluations). Thus the six restricted proposed basis tensors form a basis of that space. By the factorization just proved, each is of the form g_j C_{H_j}, g_j a positive integer and H_j a genuine planar mixed web. Also every genuine mixed web tensor has a positive INTEGER expansion in these six restricted arrays, by embedding and then restricting its all-black basis expansion.

Apply the earlier basis-rigidity proof word for word, with the six candidate arrays allowed to be positive integer multiples of genuine web counts. Boundary count entries are still nonnegative integers. It forces five arrays to equal exactly P0,...,P4 and the sixth array to equal exactly X. The equation g_j C_{H_j}(crossing)=X(crossing)=1 forces g_j=1 and C_{H_j}(crossing)=1 for the sixth array. Therefore X itself would be a genuine unrescaled mixed web count tensor, which was proved impossible. This contradiction proves the all-black theorem.

### Resulting scope

The earlier all-black transfer limitation is resolved here for every d≥3 by the explicit alternating-face/Hall-bridge argument; no assumption that a positive basis respects arbitrary clasp subspaces was needed. For n≤3 the familiar positive Temperley–Lieb and Kuperberg reductions are not contradicted; the obstruction needs n≥4. The result also does not concern degree d≤2, where known positive bases are consistent with the claim. It still does not rule out positive RATIONAL/REAL expansions using a different normalization, non-basis positive finite spanning sets, crossing diagrams, or signed geometric reductions. In particular it does not contradict the actual published signed SL4 hourglass basis, and it does not by itself resolve the literal broad closed-surface geometric reduction question in DKS.

No claim of formal Lean verification or conclusive literature priority is made. The only external combinatorial inputs for the transfer are the standard Hall maximum matching deficiency theorem and König bipartite edge-coloring theorem, and the already credited FLL boundary sign normalization. The Hall argument is exact for arbitrary graph sizes, not a finite experiment.

## Primitive normalization corollary: arbitrary nonnegative real expansions

The preceding no-go also excludes arbitrary nonnegative real (hence rational) expansion coefficients if every chosen genuine basis web has a **primitive** natural count vector (greatest common divisor of its nonzero integer boundary counts equal to 1).

For the mixed sector, the exposure proof of the five pairing rays never used integrality of the expansion coefficients until fixing the normalization. Any positive basis term on the ray of P_i must be an integer multiple of P_i, and primitivity forces it to be exactly P_i. At the crossing test word in the expansions of W and W', let q=Y(crossing)>0 be the integer value of the sixth basis array. Its coefficient in both expansions is then exactly 1/q. Replacing Y by Y/q in the rigidity calculation with nonnegative real remainders, the same five witness inequalities force Y/q=X. Since X has crossing entry 1 and all candidate arrays have integral entries, Y=qX has gcd q. Primitivity forces q=1, so Y=X is impossible as above.

For the all-black sector, each basis tensor in the zero-support alternating subspace E has all of its nonzero boundary evaluations obtained, up to sign, by permutations of the entries inside each exterior group from the fixed complementary/determinant ordered words. This follows from alternation; the common FLL signs convert magnitudes to counts, and repeated-group coordinates vanish. Hence the gcd of all its count entries equals the gcd of its restricted mixed count entries. The bridge argument shows those restricted entries are a positive integer factor g times a genuine mixed count tensor; primitivity implies g=1 and the latter tensor primitive. Apply the mixed real-coefficient rigidity proof. Thus in the all-black theorem one may replace the integer-expansion condition by arbitrary nonnegative real coefficients together with primitive natural count normalization of each basis diagram. This still does not exclude a basis of nonprimitive genuine diagrams with arbitrary fractional expansion coefficients, equivalently the possibility that some positive integer multiple of X is realizable by a web.

Further literature context: the known degree-two web bases of Fraser, arXiv:2202.01310, and Gaetz–Pechenik–Pfannerer–Striker–Swanson, *Web bases in degree two from hourglass plabic graphs*, arXiv:2402.13978, concern exactly the degree range not excluded by the all-black d≥3 theorem. General higher-rank signed diagram calculus and stranding constructions (Cautis–Kamnitzer–Morrison; *Stranding sl_n webs*, arXiv:2510.12035) do not assert the positive integral single-web basis property ruled out here. No exhaustive priority claim is made.
