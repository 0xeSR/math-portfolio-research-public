# Scope correction (independent audit, December 29, 2026)

This preserved working derivation closes the local ordinary strict-tip gap **for instantiated finite patches** (depth d ≤ m−1 for n=3^m, including level zero), conditional on the archived written tiling/odometer and support/junction inputs. Its Section 6 original final sentence overextends to every limiting patch: deeper d≥m patches have not been resolved under the original wording, which leaves “patches larger than a constant size” undefined. Such deep patches may have large absolute diameter. No full OP3 resolution or end-to-end Lean is claimed.

---

# All-order tip closure for power-of-three square sandpiles

December 29, 2026. This written proof addresses the residual tip-cap gap in R188, Pegden–Smart, *Stability of patterns in the Abelian sandpile*, arXiv:1708.09432, Open Problem 3 (p. 3). In particular it does **not** use the false inner-hex inclusion from the earlier round. The missing point can be in an actual parent tile rather than the endpoint tile. The proof works with that exact possibility.

The argument takes as established written inputs the R188 power-of-three physical tiling and odometer assembly, the contact-interface and contact-path lemmas, and the previously proved hexagonal support bound, finite/infinite support comparison and exceptional-junction exclusion. It closes the remaining ordinary strict-interior tip comparison in arbitrary order. It is not a new end-to-end machine formalization of the LPS geometric foundations.

## 1. Exact inputs and notation

All coordinates in this proof are physical coordinates unless explicitly doubled. Let D be a nonunit circle of curvature c, with ordered legs v,w,z, where v+w+z=0 and det(v,w)=det(w,z)=det(z,v)=c. Write J for 90-degree rotation. Write P for the parent associated with v. The centered tile T=T_D is closed, a union of unit squares, invariant under J, and its period-lattice translates tile the plane. For nonunit circles the only other period tiles meeting T are its translates by ±v,±w,±z; the triples T, T+v, T−z and T, T+v, T−w are touching triples, with unique shared vertices. The entire common path T∩(T+v) has these two vertices as its endpoints (R188 (F2), based on LPS §6–7).

For any nonunit tile C, the earlier R188 support lemma proves
     
    T_C ⊂ H_C = conv{(v_i−v_j)/2 : i≠j}.             (1)

The same bound holds for the noncentral curvature-one tiles, though below their square geometry is used directly. In the coordinate basis v,w, H_D has the six vertices
     
    (1,1/2), (1/2,1), (−1/2,1/2),
    (−1,−1/2), (−1/2,−1), (1/2,−1/2).              (2)

For P of positive curvature set

    X=(v−Jv)/2,  Y=(v+Jv)/2.                        (3)

The graph Γ_P is on X+Λ_P; if c_P>1 its edges join centers differing by a leg up to sign, and if c_P=1 it is the standard square grid. The open chord XY is primitive in Λ_P, is not parallel to a graph edge (otherwise its primitive vector would be an edge), and meets no lattice vertex in its interior. These are the exact premises established in the archived contact-path lemma. For c_P=1, that lemma also excludes the diagonal unit-square chord; the argument below only requires that the open chord is not along a graph edge and has no interior lattice vertex.

A parent center is called left or right if it is strictly on that side of the oriented chord XY and is the endpoint of an edge crossing the open chord. The archived interface lemma proves:

* every left parent tile T_P+p is contained in T;
* every right parent tile T_P+p is contained in T+v;
* the virtual D-periodic tile odometer restricts to the parent tile with exactly the slope prescribed by the physical parent patch.

The archived path lemma states that the union of physical common paths e(p,p') of crossed graph edges is the portion of T∩(T+v) between the two vertices J_X,J_Y where the parent endpoint tiles T_P+X and T_P+Y respectively touch both T and T+v. The archived actual-cell placement and edge proof shows that X,Y and all right points of the axis-parent contact are retained in the actual parent patch, after translating by the center of D's actual endpoint tile. Its global gluing theorem identifies the actual potential, up to additive constants and the same global affine adjustment, with these local tile odometers; its height theorem gives value 2 at physical web vertices other than the explicitly characterized exceptional terminal triple junctions.

For the power-three continuum comparison, the previous R188 hex-support reduction shows that every periodic D tile at a strictly interior limiting-patch site is either physically retained, covered by a child through the inward crossing lemma (with identical period-odometer restriction), or is one of the missing outward axis tiles at an endpoint. For the last possibility, relative to the actual endpoint tile center, the site has the form

    x = u v + s w,   u>0, s≥0, u+s<1/2,            (4)

or the reflected adjacent sector; it belongs to T+v. The earlier all-level junction argument, including the level-zero repair in TIP_CAP_ADVANCE.md, excludes every exceptional terminal junction from strict limiting interiors. We now prove the exact comparison at (4).

## 2. The contact path is the entire shared periodic edge

Use v,w,z for the leg triple and put

    h = v+J(w−z).                                  (5)

Then h/2 is one of the signed centers of the two retained P subtiles in T. Indeed the LPS child recursion, as written in R188 (F1), uses ±(1−J)v_{kj}/2, with v_{kj}=−w−Jz. Expanding gives (1−J)(−w−Jz)=v+J(w−z)=h. Since T and T_P are invariant under J, T contains the two P subtiles at ±Jh/2 as well.

The endpoint identities are

    Y−(v+w) = Jh/2,
    X−(v+z) = −Jh/2.                               (6)

For the first identity, twice the left side is −v−2w+Jv, whereas Jh=Jv−w+z=Jv−v−2w. For the second, twice the left side is −v−2z−Jv=−Jh. Consequently

    T_P+Y ⊂ T+v+w = T−z,
    T_P+X ⊂ T+v+z = T−w.                           (7)

The unique F3 vertex J_Y in T∩(T+v)∩(T_P+Y) therefore equals the unique F2 triple vertex in T∩(T+v)∩(T−z). Likewise J_X is the F2 triple vertex with T−w. They are precisely the two distinct endpoints of the simple periodic contact path T∩(T+v) (F2). Thus the contact-path lemma proves the stronger exact equality

    T∩(T+v) = ⋃_{p p' crosses open XY} e(p,p').     (8)

No monotonicity of the physical boundary, convexity of T, or inner-hex inclusion is asserted or needed.

## 3. The crossed-face region and its slice property

Let K be the closed union of graph faces of Γ_P whose interiors meet the open chord XY. We show:

(a) T∩(T+v) ⊂ K;

(b) every line perpendicular to XY intersects K in a connected set (an interval, point, or empty);

(c) for c_P>1, K is covered by the actual tiles of the crossed-face vertices, each such vertex being a left point, right point, X or Y;

(d) for c_P>1 any point on ∂K strictly to the left of the chord is in a left parent tile or one of the endpoint parent tiles.

### 3a. Star containment and inclusion of physical paths

For a triangular leg lattice the closed star of a vertex p is the union of its six incident triangular graph faces. It is the hexagon conv(p+{±v_1,±v_2,±v_3}). The six vertices of H_C+p are midpoints of adjacent vertices of this star hexagon, because (v_i−v_j)/2 is the midpoint of v_i and −v_j. Therefore (1) puts every tile T_C+p in the closed graph star of its center.

For two adjacent vertices their closed stars intersect in exactly the union of the two triangles sharing their graph edge. For example choose the two adjacent graph directions U,V with third U−V, and take the edge 0→U. In coordinates (a,b) of U,V the star is |a|≤1, |b|≤1, |a+b|≤1. Intersect this with its translate by (1,0): the result is 0≤a≤1, −1≤b≤1, 0≤a+b≤1, precisely the quadrilateral formed by the two triangles with vertices {0,U,V} and {0,U,U−V}. The other edge cases follow by a change of the adjacent leg basis and reversal. Hence every physical common path e(p,p') of a crossed parent edge lies in its two neighboring graph triangles. Both triangle interiors are met by the open chord, because the crossing is at an interior point of the edge and is transverse. Thus e(p,p')⊂K.

For a curvature-one square parent the shared physical edge between adjacent unit tiles centered at graph vertices lies in the two adjacent graph squares, and the same argument applies. Combining these inclusions with (8) proves (a).

### 3b. Connected perpendicular slices of K

Choose the two adjacent parent graph rays U,V bracketing the directed chord vector d=Y−X=Jv. In a nonunit leg lattice consecutive graph rays make an acute angle: distinct original legs of P have negative dot product by the curvature-length identity and the strict inequality of a parent's curvature below that of its child; replacing one leg by its negative gives the adjacent rays. The consecutive rays in a square graph are orthogonal. In either case U,V generate the parent lattice, and

    d=m U+n V,   m,n positive integers.             (9)

Here positivity follows since the chord is not parallel to a graph edge, and integrality follows since X,Y are parent-lattice centers. The chord is primitive, so there is no intermediate lattice point. In U,V coordinates the triangular graph is the integer grid split by the descending diagonals from (i+1,j) to (i,j+1), and the square graph is the integer grid without diagonals.

Both coordinates along the chord strictly increase. In any fundamental parallelogram whose interior the chord enters, it enters through the left or bottom edge and exits through the right or top edge (apart from the initial and final vertices). Entry has coordinate sum strictly smaller than i+j+1 and exit strictly larger; equality at an intermediate lattice vertex is excluded by primitivity. Thus in the triangular case the chord traverses the interior of both triangular halves of every visited parallelogram. For the first or last parallelogram the same strict inequalities follow from entry at its lower-left or exit at its upper-right corner respectively. It follows that K is exactly a finite union of full parallelograms in both graph cases. Successive visited parallelograms are reached by +U or +V and share a full edge.

Let a=U·d, b=V·d; both are strictly positive using (9) and the nonnegative mutual dot product of U,V. The projection onto d (using the unnormalized scalar inner product) of a visited parallelogram with lower-left corner B is the interval [B·d, B·d+a+b]. These intervals have strictly increasing left and right endpoints as the parallelograms are visited. For adjacent cells reached by +U, the common edge has projection equal to [B·d+a,B·d+a+b], exactly the overlap of the two projection intervals; similarly for +V with the overlap [B·d+b,B·d+a+b].

Fix a projection level t. The visited parallelograms meeting the line {x·d=t} form a consecutive block (possibly empty), by the monotone endpoints. The intersection of each parallelogram with the line is a closed interval or point, and the intersections for consecutively selected parallelograms share a point on their common edge by the overlap identity. Therefore their union is connected. This proves (b), including boundary levels, degenerate slices and the initial/final corners. No limiting or sampling argument is used.

### 3c. Coverage by crossed-face vertex tiles

For c_P>1, fix one graph triangle whose interior the open chord crosses. A point strictly in the triangle interior is contained in at least one parent tile by periodic tiling. The star containment in §3a forces the center of any such tile to be a vertex of that triangle, because no other graph star contains a point in the interior of that elementary face. Thus the entire closed triangle is in the union of its three vertex tiles by closure of this finite union. The chord enters the triangle interior, so the affine signed line-coordinate has both positive and negative vertex values (unless some vertices lie on the chord as X or Y, in which case there are still both signs). Every vertex not on the chord is an endpoint of an edge to a vertex of opposite sign; their edge crosses the open chord inside this visited face. Primitivity excludes an intermediate chord vertex, and a transverse opposite-sign edge cannot cross at its endpoints. Thus every crossed-face vertex is left, right, X or Y. This proves (c).

For c_P=1 we do not assert this triangular vertex classification for all four corners. Instead every admissible lattice vertex of the common physical unit-square grid is the center of a unique parent graph square, because the center lattice X+Λ_P is offset by (1/2,1/2). If that lattice vertex is in K, its graph face is visited. The chord enters and exits this square through distinct edges (or a chord endpoint at a corner), and crosses the interior of at least one graph edge along the open segment. There must be an endpoint of that crossed edge strictly on the left side. That left parent unit tile contains the center of the visited face, the common vertex of its four corner tiles. The first and final squares have this property too: the chord cannot enter and leave the same square only at two diagonal endpoint vertices, since the archived c_P=1 contact lemma excludes the diagonal primitive chord; in the actual case there are at least two visited squares. This observation will directly exclude the missing-cap case for c_P=1.

### 3d. The left boundary of K

For any triangular leg graph edge joining p,q, the entire segment [p,q] belongs to the union of their two parent tiles. Indeed each of the two elementary triangular faces on either side of that edge is covered by its three vertex tiles, as in §3c without requiring the face to be crossed. At a point of the edge outside the two endpoint tiles, the two opposite third-vertex tiles would have to meet. Their centers are not graph neighbors: in a U,V basis with diagonal U−V, for edge 0→U their difference is 2V−U, not any ±U,±V,±(U−V). The other edge cases follow by choosing a corresponding adjacent basis. Thus they cannot meet by F2. Alternatively the explicit medial-hex H_P meets an edge of the opposite star only at its midpoint, and closure of the endpoint tiles gives that midpoint as well.

K is a finite union of full grid parallelograms. Each outer boundary segment is a grid edge of a visited parallelogram. A grid edge with endpoints of opposite strict signs would be crossed in its interior by the chord and would therefore have both its adjacent parallelograms in K; it cannot be an outer boundary edge. Indeed a straight line intersects the edge only once, and a visited parallelogram containing that crossing of its boundary necessarily has it between the segment endpoints X,Y; more explicitly the increasing coordinate traverse places its sole interior crossed side either at entry from a preceding parallelogram or exit to the next. A boundary edge on the left cannot have a strictly right endpoint: since it is in a visited square, its endpoints have nonpositive signed line-coordinate, except that a chord endpoint X or Y may occur. All its vertices are consequently left crossing vertices or X/Y by (c). Every left boundary point lies on such a boundary edge; the two endpoint-tile or left-tile coverage of that edge established above proves (d). The right boundary edges, having nonnegative signed coordinate, cannot contain any point strictly left of the chord.

## 4. The inward ray forces every missing tip into K

Suppose x in (4) belongs to T+v but not T. By (2), membership in H_D+v gives

    2(u−1)−s ≥ −3/2,  hence u≥1/4+s/2.            (10)

Together with u+s<1/2 this gives s<1/6. In particular, along the segment

    y(r)=r v+s w,    0≤r≤u,

one has r+s<1/2 and s<1/6.

Every y(r) is in the union T∪(T+v). To see this, for r>0,s>0 the positive sector has the two fundamental triangles with coordinate vertices {(0,0),(1,0),(1,1)} and {(0,0),(0,1),(1,1)}. Because r+s<1/2 the site is in the interior of one of these triangles or their common edge, and star containment puts every face-interior owner among the three vertices. Membership in H_D+(v+w) would require r+s≥1/2 by the lower bound a+b≥−3/2 for H_D. Membership in H_D+w would require s≥1/4+r/2, impossible since s<1/6. By closure across the triangle seam, every y(r) is thus covered by T or T+v. For s=0, the edge segment from the centers 0 to v is covered by those two endpoint tiles, exactly as in §3d, and the same conclusion holds. The r=0 endpoint follows by closure; no positive-area or nonzero-width ray assumption is used.

At sufficiently small positive r, in particular r<1/4, (10) makes membership in T+v impossible, so y(r) belongs to T. At the far end x=y(u) belongs to T+v but not T. Since both are closed, the first entry q=y(r_*) into T+v along this ray is also in T, and r_*<u (if first entry were x, closure of T would imply x∈T). Thus by (a) q∈K.

The line of this ray is perpendicular to XY, as XY has direction Jv. Both x and q lie strictly on the inward side of XY: v·w<0 since the parents have strictly smaller curvatures than the nonunit child, and

    (x−v/2)·v = (u−1/2)|v|²+s(v·w)<0.

For q the same inequality follows from r_*≤u. The fixed tangential projection is cross(v,x−v/2)=s c, strictly between −|v|²/2 and |v|²/2 because s<1/6 and |v|²=c+c_P≥c. The unique point on the chord at this projection therefore lies in its open segment, hence in K. On this perpendicular line the point x lies between q and that chord point. The connected-slice property (b) now gives x∈K.

## 5. Every such tip site has the correct actual height

If P is a line, T is the centered axis-aligned square of side |v| in coordinates rotated if necessary. The line-parent leg formulas give, in such coordinates, legs (s_0,0), (−a,s_0), (a−s_0,−s_0) with 0≤a≤s_0=|v|. Thus (4) gives each absolute Cartesian coordinate of x strictly smaller than s_0/2, putting x in T, contrary to the missing hypothesis. This case does not use the crossed-face argument.

If P has curvature one, x∈K by §4 and is an admissible site. The square-parent observation of §3c puts it in a left parent unit tile, hence T, again contradicting the missing hypothesis.

Let c_P>1. If x belongs to either endpoint parent tile T_P+X or T_P+Y, F3 says that tile and T+v touch and have disjoint interiors. Thus their common point x is a boundary vertex of both tiles. The exact periodic D-boundary height is 2, and the actual retained endpoint P tile is a physical patch web tile. The actual height there is also 2 except at an exceptional terminal junction; the previous strict-interior junction exclusion rules that case out.

Otherwise x lies in neither endpoint parent tile. It lies in no left parent tile because these are contained in T, contradicting x∉T. By (d), x cannot be on the left boundary of K, and the right boundary is on the chord or its right side. Since x is strictly left of the chord, x is an interior point of K. By (c), a neighborhood of x is covered by the finitely many left/right/endpoint parent tiles; removing tiles not containing x, which are closed and finitely many, gives a smaller neighborhood covered only by right parent tiles. Each of the four open physical unit squares incident to x meets that smaller neighborhood in some interior points. Its owner is a right parent tile, since all tiles are unions of complete unit squares in the same physical grid. In particular each nearest-neighbor edge from x is contained in such a retained right tile. By the exact contact-interface restriction and actual odometer gluing, on every such edge the actual increment equals the virtual periodic D increment (with the same global adjustment used in the archived height theorem). The additive constants cancel when subtracting endpoint values. Summing the four increments gives exactly the predicted periodic Laplacian at x.

This handles every missing tip in (4). Reflection and the cyclic ordering let the same proof apply on the other side of each of the three D axes.

## 6. Integrating the result with the earlier strict-interior proof

For nonunit D, the earlier R188 support reduction splits each virtual period center into the following cases: a retained center, a strictly inward one-leg crossing across a finite arc, or an outward missing axis center at q_k+1. The first case has the exact physical height except the excluded terminal junction; the second supplies identical period increments on the actual child tile; the third is exactly the tip case just closed. Virtual centers having a negative sector coordinate can only be −1 in that coordinate, with the site on the corresponding axis and the relative offset at the unique extreme medial-hex vertex. Their adjacent axis center is strictly inside the finite arc and the primitive crossing proof applies in the neighboring sector. The central and curvature-one patches were independently handled by the previous unit-square proof. The previous exceptional-junction proof, with its level-zero extension, excludes all junction exceptions from strict continuum patch interiors. Thus the exact written geometry gives the periodic height at every strictly interior lattice site of every limiting patch when n=3^m, including a stronger conclusion than the question's patches larger than a constant size. No claim is made for points lying exactly on a limiting patch boundary or for other n by this argument.

The formal numerical and geometric support lemmas of prior rounds are retained, but this note is still an ordinary written proof using the archived physical tiling/odometer assembly and LPS tile theorems. A complete kernel formalization of the entire source result and independent specialist peer review are not claimed.

## 7. Reproducibility checks, not proof premises

The identities (6) were tested on all positive-parent contacts through generated depth eight, 28,492 instances. Exact materialization through depth six independently established that J_X and J_Y equal the two actual physical periodic edge endpoints in all 3,018 positive-parent contacts examined. A targeted exact rational-polygon scan (stopped after its 8,000-branch progress receipt) checked 646,217 admissible inward-strip samples, 230,497 missing endpoint sites and found a right parent crossing certificate for every one; the last scan is diagnostic only, not a premise of the geometric proof.

Sources: LPS, *The Apollonian structure of integer superharmonic matrices*, Annals of Mathematics 186 (2017), arXiv:1309.3267; PS, *Stability of patterns in the Abelian sandpile*, arXiv:1708.09432; the archived R188 powers-of-three manuscript §§2–7 (F1–F5, G1–G4, interface/path and placement/edges/gluing/height lemmas); earlier R188 hex-support manuscript and TIP_CAP_ADVANCE.md for the already established scalar support and junction reductions.
