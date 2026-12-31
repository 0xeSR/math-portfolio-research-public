# K023: a Cantor family of interior-residual ratios with one uniform faster-than-golden rate

**Scope.** This strengthens K023_interior_golden_counterexample.md from one fixed irrational input to an uncountable family of irrational inputs admitting the *same uniform area-decay rate and common prefactor*. It applies only to interior-residual algorithms for this family, not to all possible aspect ratios and not to Kenyon's shrinking-corner class. Source: Kenyon, *Tiling a rectangle with the fewest squares*, arXiv:math/9411215v1 §4 after Theorem 2. His globally uniform optimization conjecture remains open.

There exists a compact Cantor set K⊂[4/5,5/6] consisting entirely of irrational numbers, such that for **every** r0∈K the r0×1 rectangle can be successively tiled (up to one limiting point) by squares with

    A_j ≤ A_0 (19/50)^(-53) (19/50)^j,       λ0=19/50=.38<φ^(-2).

Every macro leaves exactly one rectangle strictly interior to its predecessor. Rotating and rescaling provides a Cantor set of aspect ratios >1. The family is uncountable and every member is irrational, by the exact denominator argument below. In particular this is a uniform theorem over uncountably many irrational ratios.

## Two exact parametric macros

Let J=[4/5,5/6]. Start from the 3×11 unit grid and the terminal/sensor geometry in the previous K023 certificate. In macro 1, add one extra unit rung at the far top-middle edge; in macro 2 add two parallel far unit rungs (nested to the east). The variable-conductance edge is the same near-middle parallel edge. Use n1=53 and n2=54 unit resistors respectively. For r∈J, take the special conductance r. The outer aspect is

    F_i(r)=C_i + r Δ_i²/(1+r R_i)

and the special interior rectangle has aspect r and height α_i(r)=|Δ_i|/(1+rR_i) under unit outer height. The constants are exact fractions:

    i     C_i                            Δ_i                     R_i
    1     201254839198/248764662247       −1/248764662247         144924245989/248764662247
    2     284448170107/351597274386       −1/175798637193         102416013235/175798637193

The rank-one Dirichlet proof for F_i and α_i is unchanged from the single fixed-ratio proof. For each network the exact rational verification solves its two original integer Dirichlet systems and checks the rational solution by re-multiplication.

Each macro is a genuine parametric tiling **for every real r in J**, not just at a special algebraic point. In the new standalone verifier verify_K023_interior_cantor.py, put d_i(r)=1+R_i r>0 and express all vertex potentials and face-stream coordinates as linear rational numerators divided by d_i. The old internal potentials y, response z and Δ give p_a(r)=[y_a+(y_a R_i−Δ_i z_a)r]/d_i; s and t have numerators d_i and zero, respectively. The special edge's voltage numerator is the constant Δ_i, hence its current numerator Δ_i r. The outer width numerator is C_i+(C_iR_i+Δ_i²)r. The exterior reference carries its negative, so Kirchhoff checks all vertex flux identities at the coefficient level. The parametric dual stream coordinate assignment is linear in the numerator, with the same plane rotation system as before (second extra far rung angles 280° and 80°, retaining disjoint nested parallel arcs), and satisfies every dual consistency identity exactly.

The rectangle associated to an edge is obtained by taking ordered endpoint voltage and dual coordinates. All pairwise coordinate orders used by the verifier have constant weak sign on J: it checks their linear numerator difference at both rational endpoints. Strict order/containment of the positive tile sides likewise follows from strict positive endpoint differences. The width-height equality for each unit edge is an exact linear coefficient identity, while the special edge has height numerator |Δ_i| and width numerator |Δ_i|r. For every two tiles, one coordinate axis is certified disjoint in interiors uniformly on J by this endpoint test. The sum of all areas, after multiplying by d_i(r)², is an exact quadratic polynomial equal coefficientwise to the outer width numerator times d_i(r). Thus the tile interiors are disjoint, lie inside the original rectangle and cover by area equality; the special rectangle is strictly interior on all four sides throughout J. The checker does not infer intermediate geometry from a finite sample; it verifies all orders by affine signs and all area identities polynomially.

The exact image intervals, obtained by evaluating at endpoints since F_i is strictly increasing, are

    F_1(J)=[1475258907226/1823520295191, 1793759924233/2217209203427],
    F_2(J)=[2085091212051/2577314477810, 2535251972537/3133743778666].

The rational comparison verifies that both are strictly inside J and the first lies strictly below the second. Both maps are injective contractions on J: F_i′(r)=Δ_i²/(1+R_i r)²>0 and <1, by the exact values. The area of the residual relative to the outer macro rectangle is

    ratio_i(r) = (r/F_i(r)) α_i(r)^2.

Since r,F_i(r)∈J,

    ratio_i(r) ≤ ( (5/6)/(4/5) ) [ |Δ_i|/(1+(4/5)R_i) ]²
               < (19/50)^(n_i)

for i=1,2, by the exact integer/rational power checks in the verifier. Finally 0<19/50<1 and (19/50)²−3(19/50)+1>0, proving that this rate is strictly below the smaller root (3−√5)/2. All constants and the parametric tiling coordinates are supplied in K023_interior_cantor_parametric_coordinates.json, with no decimal comparisons needed.

## Infinite coding, irrationality of every input, and the common rate

Let K be the intersection over k≥1 of the nested closed unions

    ∪_{i_1,...,i_k∈{1,2}} F_(i_1)∘...∘F_(i_k)(J).

Each interval contracts by a common factor less than one, so the nested images for every infinite binary sequence have a unique intersection point. Distinct sequences give distinct points: if they first differ at level k, the preceding composition is injective and its two next image intervals are disjoint. Every x∈K has a unique such code, since the compact intervals cover K at each level and are disjoint. The coding map is continuous (uniform contraction) and is a homeomorphism from the binary product Cantor space onto K (compact domain, Hausdorff image). In particular K is nonempty, perfect, totally disconnected and uncountable.


In fact no point of K is rational, a useful strengthening identified in independent review. Clear denominators in each F_i(r) and write it as (a_i+b_i r)/(c_i+d_i r):

    i     a_i             b_i             c_i             d_i
    1     201254839198    117246177809    248764662247    144924245989
    2     284448170107    165712590379    351597274386    204832026470.

The determinants b_i c_i−a_i d_i are exactly 1 and 4 respectively. If r=p/q∈J is in lowest terms, gcd(a_i q+b_i p,c_i q+d_i p) divides b_i c_i−a_i d_i (eliminate p and q and use gcd(p,q)=1). The reduced positive denominator of F_i(r) is therefore ≥c_i q/(b_i c_i−a_i d_i)>q. Both F_i have rational inverse fractional-linear maps on their images. If x∈K were rational, its successive tail inputs would all be rational and their reduced denominators would strictly *decrease* as the inverse maps are applied, impossible for an infinite sequence of positive integers. This proves every point of K irrational.

For x=x0∈K with code i_1,i_2,..., let x_k∈K be the aspect of the tail code i_(k+1),i_(k+2),.... Then x_(k−1)=F_(i_k)(x_k). Tile the outer x0×1 rectangle using macro i_1 with special conductance x_1, which leaves an interior rectangle of aspect x_1. Apply the next macro similarly after scaling inside it, and repeat. At macro endpoints there are no overlapping interiors and the remaining fraction is bounded by the product of (19/50)^(n_(i_k)), hence by λ0^j exactly at those square counts. Between macro endpoints there are at most 53 further square placements before finishing the next macro (maximum macro cost 54); the area is no larger than its value at the preceding endpoint. Therefore at every j,

    A_j ≤ A_0 λ0^(-53) λ0^j,

with one common prefactor independent of the code. The nested residual rectangles shrink in both dimensions (their aspect stays in J), so their intersection is a single point of zero area. The construction is a genuine all-prefix area estimate in the overall-prefactor sense, not just an endpoint subsequence rate. All r are in a fixed bounded aspect interval; no hidden aspect blowup occurs.

**Remaining distinction.** This disproves a universal *individual* lower bound and even provides a common faster rate for an uncountable compact family. It remains possible, consistent with these results, that no rate below φ^(-2) works uniformly for all rectangles (or for any full aspect interval). Both macros always leave a hole strictly inside the rectangle, and recursive holes lie strictly away from the original boundary; the earlier corner/boundary-attached theorem is entirely compatible. The exact finite proof is independently checkable rational algebra and interval signs, not end-to-end Lean verification. No external novelty priority asserted.
