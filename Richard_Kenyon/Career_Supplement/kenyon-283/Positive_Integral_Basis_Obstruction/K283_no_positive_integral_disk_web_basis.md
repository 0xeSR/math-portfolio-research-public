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
