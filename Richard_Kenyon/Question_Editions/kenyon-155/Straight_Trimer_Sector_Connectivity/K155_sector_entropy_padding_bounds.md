# K155: exact sector-to-box pressure inequality and remaining straight-only obstruction

This is a scoped complement to K155_straight_trimer_sector_connectivity.md, not a full effective pressure theorem. Straight planar trimers only.

Let Z(a,b) count closed rectangles of side lengths divisible by 3. Define p_box=lim_{3|N, N→∞} N^-2 log Z(N,N). This limit exists and equals sup_{3|a,b}(ab)^-1 log Z(a,b). Indeed every square rectangle can be partitioned into disjoint copies of any fixed a×b rectangle with two residual rectangles of widths/heights multiples of 3, tileable by all-parallel rods; the area fraction of copies tends one. The reverse inequality from the supremum is immediate. All entropies are natural logarithms per site.

Consider the free-sided width m row transfer with conserved absolute skyline residue word (at each new level one can instead relabel letters by the common phase shift; the reduced length is unchanged). At three-row time its sector is fixed irreducible word r of length k, with k≡m mod3. Let ρ_r be the spectral radius of that three-row transfer block. Root's compatibility proof makes it primitive. Its per-row exponential rate is (1/3) log ρ_r.

## Exact inverse-word padding theorem

    (log ρ_r)/(3(m+2k)) ≤ p_box.

Proof: For any fixed compatible bottom,top residue profiles b,t in {0,1,2}^m and three-multiple height H, consider the tilings between b and H+t in this sector. To their right append 2k columns with residues consisting of the letters of r in reverse order, each repeated twice. Extend these columns through height H using purely vertical rods. The combined bottom and top words reduce to empty because reduction corresponds to the free product of three order-three cyclic generators, or by deleting each final letter of r against the adjacent doubled inverse letter successively. The new width m+2k is divisible by 3. The corresponding combined profiles are in {0,1,2}^{m+2k}. Root's theorem caps the top to a fixed flat height within O(m+2k), and caps the bottom by applying the same compatibility theorem in its prescribed direction from a flat bottom to b⊕r^{-1}, translating the entire middle profile vertically by a multiple of 3. (The bottom cap exists because the two reduced words are empty.) These caps depend only on fixed profiles, not on the tiling within the strip. We obtain distinct tilings of a closed rectangle of width m+2k and height H+O(m+2k), chosen divisible by 3. Primitivity gives the same leading growth exponent for the b,t matrix entry as ρ_r. Divide by H(m+2k) and let H tend to infinity at fixed width to obtain the inequality.

In particular any sequence of sectors with k=o(m) and normalized strip entropy approaching a candidate pressure can attain the same limiting lower bound with closed rectangles. At k=0 the padding is unnecessary.

## Exact entropy upper bound from horizontal choices

For arbitrary row transfer in the sector r, j horizontal rods placed in that row occupy disjoint consecutive triples of columns all at the same absolute skyline height. Each such triple has equal residues and may be deleted from the current word without changing its reduction. Consequently m−3j≥k. A set of j disjoint length-three intervals in a line of width m can be placed in exactly binom(m−2j,j) ways (subtract two sites per interval). All remaining currently empty row sites must start vertical rods; occupied row sites are determined by previous frontier. Thus every row has at most

    U(m,k)= Σ_{0≤j≤floor((m−k)/3)} binom(m−2j,j)

outgoing transitions, including multiplicities. Intermediate absolute residue states have same k under each tile update (or common relabeling in the moving state convention). Hence ρ_r≤U(m,k)^3 and

    log ρ_r/(3m) ≤ log U(m,k)/m.

The upper bound tends to zero uniformly as k/m→1, by binom(m−2j,j)≤binom(m,j) and the binary entropy bound on Σ_{j≤εm} binom(m,j). Since p_box≥log2/9 by independent 3×3 all-horizontal/all-vertical choices, extreme high-defect sectors cannot be entropy-maximal. This estimate does NOT rule out a fixed positive intermediate density of surviving letters. In that regime the padding ratio m/(m+2k) is bounded away from 1, so combined inequalities cannot establish equality of maximum strip entropy with neutral entropy.

## Remaining obstacles

1. Neither upper bound shows that maximal sector per-site entropy has k=o(m) or is ≤neutral-sector entropy. Transfer dynamics can move surviving letters during rewrites; deleting fixed survivor columns is not a well-defined injective transformation of entire strip tilings.
2. Arbitrary cut patterns in rectangles can cross side boundaries. Free-sided strip entropy cannot simply replace all boundary-conditioned tile-pattern entropy in the subadditive upper estimate. A near-line path along tile edges can produce jagged boundaries of thickness≤2, but its residue word can have linearly deep null parsing, so root's sharp lower bound prevents uniform o(width) rectangular cap by this route.
3. Reflection gluing sends trimer phase s→−s, unlike the domino phase of order two. Reversing a word alone is not its inverse in the order-three free product; inversion requires doubling letters. Stretching only seam columns creates horizontal trimers crossing the stretch/nonstretch interface of lengths four or five, which need not be tileable. No valid bounded-cost inverse-sector entropy-preserving injection found.
4. Classical Ghosh–Dhar–Jacobsen arXiv:cond-mat/0609322 §§III–V already supplies sector invariant, transfer enumeration, and ground-sector numerical pressure. Here exact padding and row upper bound supply partial inequalities, not a matching effective thermodynamic enclosure. No claim of full K155 resolution or new numerical entropy value.
