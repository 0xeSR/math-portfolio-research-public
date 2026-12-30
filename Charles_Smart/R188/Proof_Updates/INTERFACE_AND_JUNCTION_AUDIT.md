# R188 all-size square: interface and exceptional junction audit

## New exact formal results

Eleven new named theorem declarations in three Std-only Lean 4.33 modules compiled strictly and passed independent `leanchecker`, with only ordinary foundations and no `sorryAx`.

- `InterfaceCrossing.lean` (3 declarations): primitive edge interior exclusion, fundamental triangle lattice-point classification, and arbitrary primitive-edge recursive crossing split.
- `JunctionBurn.lean` (3 declarations, importing the unchanged frozen `SandpileBurn.lean`): strong propagation around a tile boundary with one freely weak exceptional vertex, rule forcing clearance with three distinct missing neighbours, and the actual adjacent-unit-square junction case.
- `JunctionHeights.lean` (5 declarations): exact four-times-height curvature-one diagonal junction sum = -4, unit-square admissibility, slope parity shift, and the arithmetic conclusions for the two periodic trace arguments (conditional on their sums).

These are new exact proof steps of the retained written manuscript, not a complete end-to-end Lean verification of its all-size placement.

## Continuous geometry reduced to integer crossing

Let `(P,D)` be the contact and use the notation X,Y,Z of the original interface lemma. Put U=Z-X=v(C_j,P) and W=Y-Z=i v(P,C_k). Then U,W lie in the parent lattice and

    det(Y-X,U)=|v(P,D)|²-c_D=c_P,
    det(U,W)=-c_P.

Since the parent lattice has index c_P, U,W are an integral basis. With origin X and ordered basis (U,W), the three points are X=(0,0), Z=(1,0), Y=(1,1). Orientation reverses because det(U,W)<0. Thus a point p lies physically to the left of XY iff p_y<p_x. The integral triangle has precisely the three lattice vertices (first new theorem). Each triangulation edge is primitive in the parent lattice by its leg description: consecutive legs form a lattice basis; the third is their negative sum. The basis change is unimodular and preserves primitivity.

For p=(a,b), q=(c,d) on opposite sides, put N=da-bc and W0=a-b+d-c>0. The crossing of the diagonal has the coordinate (N/W0,N/W0). The open crossing condition is exactly 0<N<W0. If p is not Z, either b<0 or a>1. The line meets the horizontal side when b<0<d and 0<N<d-b; otherwise it meets the vertical side when a>1>c and 0<N+b-d<a-c. Equality N=d-b in the b<0 case would make Z an internal lattice point of a primitive edge, impossible. The exact disjunction is `crossing_split`. This fixes the omitted justification for the original statement that each left point except Z belongs to one of the two recursive contact sides. The point physically left of either side is the left endpoint in these inequalities. The inherited F1 inclusion supplies the required subtile for each recursive subcontact whose curvature strictly decreases. The smaller-contact slope computation is the conjugate of the center computation and uses a(C_j,P)=A_P v(C_j,P). The reflection x↦v−x supplies the right side. Thus no new crossing assumptions or finite enumerations are used by this particular geometric induction step.

## Local odometer and junction dependencies checked against primary LPS paper

Primary source: Levine–Pegden–Smart, arXiv:1309.3267: https://arxiv.org/pdf/1309.3267. The actual statements used in the written proof correspond to LPS §7.3 (T3–T5), §9.8–9.9 compatibility, §10.2 neighborhood heights, §10.3 interior heights, and proof of §10.5 (maximality). LPS defines a touching pair to have a boundary path with at least two vertices. Hence these primary T3–T5 assertions really do give proper intersection, not merely point contact, for the positive-curvature non-unit cases stated. The LPS line/unit cases require separate checks; the manuscript treats those separately. LPS §10.2 distinguishes full unit-square coverage for RR/SU from mere neighborhood coverage for LL; the manuscript's G3 adopts precisely this difference. The maximality argument at the end of the manuscript uses the stronger connected-infinite-set statement proved inside LPS §10.5, rather than an unjustified finite-set variant.

For the curvature-one `U_l` diagonal junction, multiply the elementary unit-square formula by four. In doubled corner offsets X,Y and doubled slopes S,T, the height polynomial is S X+T Y−l X Y. The opposite tile has doubled slope (S+2l,T−2l+2), and summing the four exact local differences gives −4. This is delta=-1 after division by four. Integrality follows whenever S,T are both congruent to l mod 2; the exact parent-child slope change toggles the parity. The heavier junction cases follow from the original periodic trace comparison if one has the geometric class counts and compatible reflected potential; the new module checks only the last algebraic consequence, not these periodic existence/count premises.

The descending string argument uses two adjacent unit squares clean except possibly their common marked vertex. There are three distinct outer neighbors at that vertex, cleared by the cycles. The inequality lap(u)(p)+missing(p)≤2 excludes the vertex when lap(u)(p)≥0, even for delta=-1. The new JunctionBurn module verifies this exact rule and the needed weak-cycle propagation for arbitrary cycles. It does not synthesize the ordered string incidence across all patches.

## Remaining honest obligations

The written original proof has concrete contact, complex, area, gluing, height and burning arguments. This audit independently checked the local cited LPS statements and supplied formal details of the critical normalized crossing and weak-junction steps. It has not formally integrated (i) the recursive cell/patch generation and actual full complex with every face/edge incidence and right/left chain identified, (ii) all physical corner and line slope identities constructing actual compatible tile restrictions, (iii) global integer periodic potentials and exact face neighborhood class counts, (iv) the all-size descending patch/string traversal producing its actual weak-clean hypotheses, or (v) the continuum support/area comparison. These are material scope limits. No full Lean claim, external priority, specialist endorsement or independent verified resolution should be inferred.

## Replay

From this directory with Lean 4.33 on PATH:

```
lean -DwarningAsError=true -o InterfaceCrossing.olean InterfaceCrossing.lean
LEAN_PATH="$PWD" leanchecker InterfaceCrossing
lean -DwarningAsError=true -o SandpileBurn.olean SandpileBurn.lean
LEAN_PATH="$PWD" lean -DwarningAsError=true -o JunctionBurn.olean JunctionBurn.lean
LEAN_PATH="$PWD" leanchecker JunctionBurn
lean -DwarningAsError=true -o JunctionHeights.olean JunctionHeights.lean
LEAN_PATH="$PWD" leanchecker JunctionHeights
```

The strict and kernel receipts and SHA256 manifest for each new module are colocated. An empty successful leanchecker output is normal.

## Additional actual contact-star geometry

`ContactStar.lean` adds three strict and independently replayed theorems (14 new declarations total). In parent lattice coordinates the six neighbours of a vertex are ±(1,0), ±(0,1), ±(1,1). The union of its actual six triangles equals the rational hexagon `|x|≤1, |y|≤1, |x−y|≤1`, by explicit barycentric decomposition in every direction. The hexagon is convex under arbitrary nonnegative rational interpolation, proving the interval premise used in the original complex-edge proof. Hence an open contact segment meets that star in one interval, and the triangles around the vertex encountered by that segment are consecutive; no hidden disconnected revisit is possible. This does not itself generate every physical face or identify all endpoint faces. Replay as above with module `ContactStar`.
