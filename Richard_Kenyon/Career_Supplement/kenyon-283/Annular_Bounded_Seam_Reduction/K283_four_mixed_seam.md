# All four seam crossings: positive annular multiweb reduction in arbitrary rank

## Exact scope and literature
Douglas–Kenyon–Shi, *Dimers, webs, and local systems*, arXiv:2205.05139v1 §5 (p.19) asks how skein relations can geometrically reduce higher-rank webs as in §5.2. Pylyavskyy, *Cylindrical dimers and monomial immanants*, arXiv:2611.29860v2, Theorems 1.5–1.6, proves arbitrary annular positivity in ranks at most four and identifies unrestricted positivity with the still-open corresponding Stembridge interval-product conjecture. Our theorem below extends positive annular reduction to every rank if the **total geometric crossing multiplicity** of one radial seam is at most four, including arbitrary orientations. This is not a reduction of arbitrary webs on general surfaces or unrestricted annular seam width. No claim of resolving the full source.

## Definitions and theorem

Let H be a finite r-regular bipartite multigraph embedded on an annulus, with each parallel edge drawn as a distinct parallel arc. Color its edges by [r] so each color is a perfect matching. For a fixed radial seam, write
[
 Z_r(x)=\sum_{\mathcal C}\prod_i x_i^{\omega_i(\mathcal C)},
]
where omega is oriented seam intersection of the matching (black-to-white). This is symmetric Laurent. Write e_j=e_j(x), f_j=e_j(x^{-1}) and work on e_r=1 (SL_r monodromy). Each e_j or f_j is the trace of an exterior-power essential oriented circle. A product represents disjoint parallel essential circles with the respective exterior labels; the constant represents the empty web. We prove:

**Theorem.** If the seam crosses at most four individual edges of H, then Z_r, on e_r=1, is a nonnegative integer linear combination of these essential-circle products. The claim remains true for collapsed multiwebs with standard factorial normalization.

**Kempe observation.** The union of any two colors comprises disjoint embedded alternating simple cycles, including bigons. Orient the first color black-to-white and the second white-to-black. Any embedded simple annular circle has algebraic intersection 0 or ±1 with the radial seam. If every seam crossing in a two-color union has the same oriented sign, no two crossings belong to the same component. Switching colors on any one component is a reversible operation. In particular, for exactly two such crossings, toggling just the component of one crossing leaves the other crossing unchanged. Switches on disjoint color pairs commute.

**Rank-four comparison.** For r≥4, fix four active color names and group colorings whose remaining r−4 colors avoid the seam by the ordered collection of their r−4 full matchings. The residual graph is an annular 4-regular bipartite multigraph. By Pylyavskyy Theorem 1.6 its winding polynomial is elementary-positive after imposing e_4=1 (his height normalization differs from oriented winding by a common integer shift, hence a power of e_4). Thus the sum over all such residual graphs is elementary-positive at rank four. Its seam pattern counts for any specified pattern using ≤4 fixed active colors are exactly the original H counts: the restriction on inactive colors is automatic for this pattern, and grouping partitions those colorings uniquely. Throughout the proof, interpret counts A,B,... in a specified set of color names; all counts are invariant under permutation of names. We may therefore hold these counts fixed and evaluate formulas at artificial rank 4, even when H originally has more colors. The rank-four coefficients in the specific displayed mixed elementary products below must be nonnegative, since after f_j=e_{4-j} these products become **distinct polynomial monomials** in the algebraically independent generators e_1,e_2,e_3.

If r≤4 the result is simply the credited theorem of Pylyavskyy. Assume r≥4 henceforth.

## Case 2+2

There are two positive and two negative crossings. In each definition all written colors are distinct, unless repeated explicitly; braces describe unordered lists on the two specified positive or negative seam edges. Every count includes all compatible orders on those edges.

| Symbol | positive list | negative list | net monomial |
|---|---|---|---|
| A | a,a | b,b | x_a²/x_b² |
| B | a,a | b,c | x_a²/(x_b x_c) |
| C | a,c | b,b | x_a x_c/x_b² |
| D | a,c | b,d | x_a x_c/(x_b x_d) |
| E_a | a,a | b,a | x_a/x_b |
| E_b | a,b | b,b | x_a/x_b |
| E3 | a,c | b,c | x_a/x_b |
| F1 | a,a | a,a | 1 |
| F2 | a,c | a,c | 1 |

Full Laurent-orbit coefficients of x_a/x_b and 1 are respectively E=E_a+E_b+(r−2)E3 and F=r F1+binom(r,2)F2. The six monomial orbits A,B,C,D,E,F exhaust all possible net exponents (each occurs in the ordinary sum over distinct monomials, with no duplicate permutations). Elementary comparison gives the expansion in the following order:
[
\begin{array}{c|l}
e_1^2 f_1^2&A\\
e_1^2 f_2&B-2A\\
e_2 f_1^2&C-2A\\
e_2 f_2&D-2B-2C+4A\\
e_1 f_1&E-B-C-(r-2)D\\
1&F-r[A-B-C+E-(r-3)D/2].
\end{array}
]
These identities are in the Laurent symmetric ring; an independent exact coefficient-expansion script accompanies this proof. The first four coefficients do not depend on artificial rank, so are nonnegative by rank-four comparison.

The fifth coefficient is affine in r, with slope E3−D≥0. To see this, take D-colorings with the specified positives {a,c}, negatives {b,d}; swap c/d component containing the negative d crossing. The c/d union's two crossings are positive c and negative d, both same oriented sign when orienting c along and d opposite black-to-white. They are therefore in distinct components. The swap changes only negative d→c, gives E3-colorings, and is injective (the crossed component is the same cycle as before). Thus E3≥D and the fifth coefficient, nonnegative at rank four, is nonnegative for all r≥4.

Divide the sixth coefficient by r. Substitution yields
 F1 + (r−1) F2/2 − A + B + C − E_a − E_b − (r−2) E3 + (r−3) D/2.
Its slope is (F2+D−2E3)/2. We prove it nonnegative by an intersection argument. Fix positive colors {a,c} and use two injections to the F2-coloring set with negatives {a,c}:

* From E3-colorings with negatives {b,c}, switch a/b cycle containing negative b. It cannot contain positive a, by the same-sign observation. Image size = E3.
* From E3-colorings (renamed/rebalanced) with negatives {a,d}, switch c/d cycle containing negative d. Image size = E3.

Each injection's image membership means that undoing the indicated switch in the resulting F2-coloring recovers a valid source with the specified positive list and respective negative list. On the intersection, undo both switches. The two color pairs are disjoint; the switches commute, leave positives unchanged, and now give negatives {b,d}. This maps the intersection injectively into the D-coloring set: from the resulting coloring, identify the cycles containing the b and d negative crossings and toggle both back. Inclusion-exclusion gives 2E3≤F2+D. Thus the slope is nonnegative; rank-four comparison supplies the nonnegative starting value. This closes the previously missing constant.

## Case 3+1

Three positive crossings and one negative crossing. Define:

| Symbol | positive list | negative list | net monomial |
|---|---|---|---|
| A | a,a,a | b | x_a³/x_b |
| B | a,a,c | b | x_a² x_c/x_b |
| C | a,c,d | b | x_a x_c x_d/x_b |
| D1 | a,a,a | a | x_a² |
| D2 | a,a,c | c | x_a² |
| E1 | a,a,b | a | x_a x_b |
| E2 | a,b,c | c | x_a x_b |

Full coefficients of x_a² and x_a x_b are D=D1+(r−1)D2 and E=2E1+(r−2)E2. Comparing the five monomial orbits gives:
[
\begin{array}{c|l}
e_1^3 f_1&A\\
e_1 e_2 f_1&B-3A\\
e_3 f_1&C-3B+3A\\
e_1^2&D-A-(r-1)B\\
e_2&E-2D+2A+(r-2)(2B-C).
\end{array}
]
The first three are independent of r, hence nonnegative by rank-four comparison. The fourth has slope D2−B≥0. Inject B-colorings into D2-colorings by switching the c/b component at negative b: positive c and negative b are on distinct components by the sign observation. This is invertible and preserves the positive list.

The fifth coefficient has slope E2−2D2+2B−C. Fix distinct a,b,c,d and use injections to the E2-coloring set (positives {a,b,c}, negative c).

* From the D2-coloring set with positives {a,a,c}, negative c, switch a/b-cycles to change **one** of the two positive a crossings to b. Their cycles are distinct because both crossings have the same oriented sign. The two choices have jointly injective images: given an image recover the input by switching the unique positive b crossing, thereby identifying the choice as well. Image size 2D2.
* From the C-coloring set with positives {a,b,c}, negative d, switch c/d cycle containing negative d (distinct from positive c). Image size C.

For an output in the intersection, undo both switches, which commute as their color pairs are disjoint. The resulting B-coloring has positives {a,a,c}, negative d. For each such B-coloring at most two intersection outputs are possible: choose which of the two a crossings to change to b, and the d crossing's component determines the other switch. Thus the intersection has size at most 2B. Inclusion-exclusion yields E2≥2D2+C−2B. Hence the fifth coefficient has nonnegative slope and is nonnegative at rank four, completing this case.

Case 1+3 follows by replacing each x_i with x_i^{-1}.

## Other seam sign patterns

For a one-sign seam of d≤4 crossings, Z is homogeneous of degree d (after reversing variables if needed). Every symmetric homogeneous polynomial of degree d has unique integer coefficients in products of e_j indexed by partitions of d. If r≥d, these bases map bijectively under specialization to d variables. Specialization x_{d+1}=...=x_r=0 selects precisely the colorings whose outside colors avoid the seam. Group by those outside matchings; Pylyavskyy's theorem in rank d proves positivity. Therefore the original stable elementary coefficient list is nonnegative. For d=0 the constant is a cardinality.

For 1+1 seam, C=r D1 is the constant count, A the coefficient of x_a/x_b for distinct a,b. One swap at negative b injects A-colorings into both-a colorings, so Z=A e_1 f_1+r(D1−A). For 2+1, A is coefficient of x_a²/x_b, B coefficient of x_ax_c/x_b for distinct a,c,b, C=D+(r−1)E coefficient of x_a, with D both positive and negative a and E positives {a,c}, negative c. Elementary coefficients of e1² f1, e2 f1, e1 are A, B−2A, C−A−(r−1)B. Splitting either repeated positive a with a fresh c proves B≥2A; the negative component in an A-coloring lies on its own cycle and switches to all a, giving D≥A; inject B-patterns into E by switching negative b→c, giving E≥B. Thus C−A−(r−1)B=(D−A)+(r−1)(E−B)≥0. Reverse variables to obtain 1+2. These are the earlier bounded-crossing cases included for completeness.

## Normalization and what this does NOT prove

For embedded SL_r multiwebs on an annulus with their standard positive cilium normalization, diagonal holonomy gives the same winding polynomial (up to the common normalization from unlabeled parallel edges and determinant-one shifts). Generic diagonalizable holonomies are dense, so Laurent equality gives the trace identity for any flat holonomy. Collapsing multiplicity m on an edge divides by m!, uniformly over colorings; each subset assignment to the collapsed edges corresponds to exactly product m! orderings of the strands, so the normalized Laurent polynomial has integer coefficients. The elementary algebra of symmetric Laurent polynomials over Z is Z[e_1,...,e_r,e_r^{-1}], and specializing e_r=1 gives Z[e_1,...,e_{r-1}]; coefficient integrality therefore survives the positive rational division. If elementary monomials coincide in SL_r (some low ranks), combine their nonnegative coefficients.

These are positive geometric trace reductions into labeled parallel simple circles, not a procedure for selecting a particular subgraph of H, nor a confluence result for local vertex elimination on arbitrary surfaces. Unrestricted K283 remains open. The prior rank-four theorem is explicitly credited; the new step is the bounded-geometric-width arbitrary-rank extension.
