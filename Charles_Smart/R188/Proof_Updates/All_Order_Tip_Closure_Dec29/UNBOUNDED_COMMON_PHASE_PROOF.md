# An unbounded common-phase obstruction to the all-depth interpretation of Pegden–Smart OP3

## Exact result and source interpretation

For every integer t≥9 put b=12t and m=b+4, n=3^m. In the north-east circle tree, start at root U1, take child index 2 followed by b−1 copies of index 0, and then suffix 2,1,2,2. This is a depth-m circle D with three positive Ford parents, hence a limiting continuum patch not instantiated in the finite n configuration. Its curvature is c=76b²+92b+28 and its legs in cyclic order are
(-7b−4,-6b−4), (8b+5,-4b−2), (-b−1,10b+6).
The exact construction and support recursion are those in R188's independently audited power-three tiling proof, based on Levine–Pegden–Smart.

**Theorem (common phase).** There is no translation of the standard periodic real lattice Laplacian pattern π_D that agrees at all strict interior lattice sites of this limiting patch. In fact the following six lattice sites suffice, specified in doubled offsets from the actual terminal cell triple point ρ:
   
| Doubled offset | Actual height |
| --- | --- |
| (-5b/2−2, -3b/2−2) | -1 |
| (-b/2+4, 0) | 2 |
| (0,-b) | 2 |
| (-b−2,2b) | 2 |
| (0,0) | 1 |
| (-7b/6−2,7b/6) | 1 |

All six have distance at least b/200 from the outer boundary of the limiting patch; the witness diameter is at least 7b/4. Therefore there is no universal absolute diameter cutoff or fixed-width boundary buffer that produces a *single phase* for every deeper limiting patch. This does not falsify the separate theorem for instantiated d≤m−1 patches, which all have an exact phase without any buffer. It also does not settle the interpretation of OP3 in which an independent r-match translation is permitted at every site within a ball known to lie entirely inside the patch. Our six sites force no match on a sufficiently large ball containing them (radius O(b)), but that ball is not established to stay inside this patch. The primary source explicitly leaves the phrase “larger than a constant size” for discussion. Do not portray this as a proof or disproof of every possible formulation of the authors' conjecture.

## Proof and arithmetic reproducibility

Primary sources: Pegden–Smart, arXiv:1708.09432, printed p.3 (OP3 and preceding r-match definition); Levine–Pegden–Smart, arXiv:1309.3267, §4.2 and Lemma 7.3 (Ford tiles and physical parent subtile relations). The established written R188 power-of-three tiling manuscript supplies the exact cell placements, terminal parent tile centers/slopes, gluing, height and least-action theorems. These analytic and physical inputs are not re-formalized by the arithmetic certificate.

The family begins with Ford denominator b+1 and parents line T, unit U0, and Ford denominator b, then takes the fixed suffix. Its three final parents have denominators 3b+2, 2b+1, 5b+3 and negative numerators 3, 2, 5 respectively. All circle positions/legs follow directly by the source child formulas. The terminal cell center is o; the common point ρ=o+((b+1)/3,0). In doubled coordinates relative to ρ the three actual parent square centers are (−(3b+2),−(3b+2)), (2b+1,−(2b+1)), (−b−1,5b+3). The actual doubled relative slopes from the terminal cell formulas are (3,7/3),(2,−8/3),(−5,1/3); subtract the common vector (0,1/3), harmless for the Laplacian.

Every one of these bounded-numerator parent squares decomposes in finitely many F1 steps into Ford numerator −1 squares of side b or b+1. The standard nonline child tile has 76 distinct such square records (center,side,slope) and the actual terminal-parent union has 38. The centered negative-numerator-one Ford potential on the square of side q is −|x+y|/2 up to a constant in physical coordinates, when its slope is normalized to zero. For q=1 this agrees with the mixed quadratic coefficient −1 at the four vertices up to a constant. For q≥2 the two q−1 parent squares lie at doubled offsets ±(−1,1), with zero slope shift and unchanged x+y. The remaining unit U0 squares have doubled offsets ±(q−1,q−1), and doubled slopes ∓(1,1); their potential is affine, matching the appropriate sign of −|x+y|/2. This proves the identity by F1/G1 recursion and overlap consistency, including q=2. It is not a finite inference.

For a doubled square center H=(H_x,H_y), doubled slope S and side q (in physical units), the square's doubled-coordinate domain obeys |x_i−H_i|≤q. Multiply every unit edge increment from x to x+δ (δ=±(2,0),±(0,2)) by four; it is exactly
S·δ + |x_1+x_2−H_1−H_2| − |x_1+x_2+δ_1+δ_2−H_1−H_2|.
This follows from the centered formula, with the affine slope term. In the actual terminal union each witnessed site's four adjacent squares and each of its nearest-neighbor edges belong to square subtiles; the archived gluing identifies the actual increments with these expressions, and the background φ contributes 1 to the Laplacian. In the standard tile a vertex is interior iff all four adjacent square centers are contained in the tile union. At an interior vertex use the same sum of four increments, plus 1; at a tile-boundary vertex use the LPS boundary height 2. A rectangular subtile containing both edge endpoints contains that unit edge; the finite explicit union guarantees one such subtile. All quantities are exact.

The symbolic verification script builds the circle recursion and the 76/38 records with exact SymPy rational identities, verifies the parity and two-sided coordinate bounds, proves the specified terminal heights at the six affine sites uniformly for b≥12 (fix signs of affine inequalities beyond that bound), and checks their exact rational strict support margins. For each selected sector, if u_num,v_num are the determinants of the doubled physical site relative to o, their sector coordinates are u_num/(2c),v_num/(2c). The script proves u_num,v_num≥b²/3 and 2cK(A,B)/3−A u_num−B v_num≥b²/2 for b≥108. Here K(A,B) is the exact finite rational Euclidean support series. Leg lengths are ≤12b, and A+B≤3, so every site is at least b/200 from both sector axes and the witnessing outer support plane. Thus a ball of this radius remains inside the sector and strictly below the outer support plane: it is entirely in the limiting patch.

## Exhaustive unbounded phase exclusion, no reliance on symbolic solver

Anchor at the first witnessed height −1 site. Let its candidate image in one fundamental T_D tile have physical integer coordinates (u,v), so doubled phase coordinates are (2u,2v); every period class has such a representative. If its predicted height equals −1 it is not on the T_D boundary (height 2). Either it is in the interior of a numerator-one leaf square, which forces its leaf diagonal 2u+2v=H_x+H_y, or it belongs to the boundary of some leaf, which forces one leaf edge 2u=H_x±q or 2v=H_y±q. These 65 distinct affine lines exhaust all possible anchor phases.

Each of the other five witnessed offsets from this anchor has both leg-basis coordinates strictly between −1 and 1, verified by positive quadratic coefficients in b−12. By the prior H_D containment, the anchor tile and any containing shifted tile each have relative coordinates in [−1,1]. Hence each required integer period translation j v_0+k v_1 has |j|,|k|<3. Enumerating |j|,|k|≤2 covers every possible period class image of every witness. No omitted large shift can affect the result.

Set b=12t. On any of the 65 lines the two unknown phase coordinates reduce to one free integer. All square membership inequalities for witnesses, their four adjacent square centers and their four edge endpoints are comparisons of u or v against affine-in-t integer thresholds (take floor/ceiling after doubling). Every absolute-value increment changes sign only across affine thresholds in u+v. Since all doubled vertices and square-center coordinate sums have even parity, crossing a sign change over one doubled step of ±2 occurs only at d=−2 or d=0 (or their reflected case), so the exact value of each absolute-value difference is determined by these signs. Thus these threshold comparisons determine every witness's period height. The script constructs thresholds for every possible shifted leaf rectangle, every relevant coordinate displacement e∈{−2,−1,0,1,2}, and both absolute-value sign boundaries. There are 1802 distinct u thresholds, 1322 v thresholds, and 1616 u+v thresholds.

On each anchor line one coordinate is fixed or u+v is fixed, so all comparisons become either independent affine sign tests in t or comparisons of the only remaining integer coordinate to an affine-in-t integer threshold. For a finite set of affine functions a t+d, their order for integer t≥T is fixed if (a_j−a_i)T>d_i−d_j whenever a_j>a_i; equal slopes are already ordered by constants. The script computes this inequality exactly, grouping by slopes and using maximal/minimal intercepts. For all 65 lines all independent signs and threshold orders stabilize by **T=9**. For every free-coordinate interval (-∞,a_0], [a_i+1,a_{i+1}], ..., [a_last+1,∞), all its sign comparisons are constant and its feasibility is permanently fixed; differing slopes have strict ordered values from T onward, and identical functions are deduplicated. It is therefore sufficient to enumerate one exact integer representative of each such interval at t=9: choose a_0−1 and each a_i+1. The sign vector and hence exact period heights of any later candidate in the corresponding interval equal those at the representative at t=9. Evaluating the same representative more than once across intersecting lines is redundant, not a coverage omission.

The independent integer enumeration finds 153,398 distinct representatives, 21,127 in the anchor fundamental tile's bounding box. Exactly 2481 have anchor height −1; the counts surviving the next five required heights are 152, 18, 12, 10, and **0**. This is a finite, exact certificate for every integer t≥9, not a statistical extrapolation or an unverified numerical observation. The optional independently generated QF-LIA source phase.smt2 also covers all t≥1 and was reported UNSAT by Z3; the theorem stated here needs only the explicit arrangement enumeration for t≥9.

Reproduce in this directory using Python 3 and SymPy:
    python3 verify_symbolic_geometry.py
    python3 arrangement.py
Optional exact SMT crosscheck with installed Z3 Python-compatible system library:
    python3 make_smt.py
    python3 z3eval.py phase.smt2

The symbolic geometry and arrangement receipts are included. This is a self-contained exact arithmetic certificate coupled to the cited ordinary written physical tiling theorem. It is not end-to-end Lean formalization of the infinitely many physical sandpile systems. No external publication or peer-review claim.
