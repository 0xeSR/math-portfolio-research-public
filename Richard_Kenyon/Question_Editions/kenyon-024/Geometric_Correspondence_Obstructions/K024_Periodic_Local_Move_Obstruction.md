# K024: Newton polygon obstruction to periodic local gadget bijections

## Exact source and interpretation

Kenyon–Propp–Wilson, *Trees and Matchings*, arXiv:math/9903025v2, §7, p. 29, ask for a weighted bijection analogous to their octagon-square correspondence. That analogy motivates a periodic local transformation of weighted matchings into the square-tree Temperley overlay, with a choice of labels or local constant multiplicities allowed. The following obstruction covers all sequences of disk-supported local matching replacements preserving outside occupation classes up to a constant, even after taking different finite-index superperiods, and after arbitrarily changing weights on local decorations as long as they have that exact classwise replacement property. It is independent of entropy and individual mark assignments.

It does not rule out nonlocal transforms, transformations that mix nonlocal flux sectors, or a genuinely different notion of weighted correspondence. The original source is open-ended, so this is not claimed as a complete answer to every possible interpretation.

## Theorem

Consider two periodically weighted bipartite dimer graphs D and T, the 12–6–4 flag graph at unit weights and the square-tree overlay with directed weights 25,25,14,1 (equivalently its periodic gauge used in the K024 manuscript). No periodic finite-depth sequence of finite contractible-local replacements can transform D into T with the following property: for every replacement and every fixed exterior occupation pattern, its weighted matching partition sum is multiplied by one positive constant independent of the pattern. This remains true if the two graphs are first represented in enlarged finite-index period cells, identified by any linear lattice isomorphism, or if the replacements insert/delete auxiliary local labels and gadgets whose total classwise masses are constant.

## Proof

Embed the periodic graphs in a torus obtained by quotienting by their periods. Relative to a fixed reference matching, a matching determines its homology flux (the oriented symmetric difference is a 1-cycle). Equivalently the flux can be recorded by the total signed number of crossing edges of two cuts. A replacement supported in an embedded topological disk has the same outside port occupations on its two sides, so every before/after pair has the same relative flux, up to a deterministic shift accounting for the choice of reference matching. One can take cuts away from the disk and see this directly. If the replacement adds vertices, the flux can alternatively be defined by the same signed crossing vector on the external edges; interior changes are contractible. Thus for each fixed exterior configuration, both inside completion classes carry one common flux, and classwise mass equality up to a fixed factor implies equality of the total flux-resolved partition sums up to that factor and common reference shift.

Apply this to every sequential disk replacement on a sufficiently large periodic torus. A finite-depth periodic schedule of finite local replacements can be ordered inside one supercell torus large enough for its support disks to embed. Positive factors multiply, deterministic shifts add. Consequently the two weighted flux-support sets must have convex hulls equivalent by translation and the induced linear lattice-coordinate change.

For a toroidal bipartite Kasteleyn matrix, the coefficient of each Laurent monomial of its signed determinant is the flux partition sum with a sign depending on sector (Kasteleyn rule; see Kenyon–Okounkov–Sheffield, *Dimers and amoebae*, arXiv:math-ph/0311005, §3). In particular its Newton polygon is exactly the flux-support convex hull, up to translation from the orientation/reference convention. This statement is independent of a constant normalization or multiplying rows/columns by monomial gauges. The supplied K024 symbols are
    P_D=11−w−w^−1−z−zw^−1−z^−1−z^−1w,
    P_T=13−w−w^−1−5z−(14/5)z^−1.
Here the T determinant is allowed its common factor of five, irrelevant to support. Their Newton polygons are respectively the six-vertex hexagon with vertices
    (0,1), (−1,1), (−1,0), (0,−1), (1,−1), (1,0)
and the four-vertex diamond with vertices
    (1,0), (0,1), (−1,0), (0,−1).
All listed monomials have nonzero coefficients and all are exposed vertices; the constant monomial lies in the interior.

Enlarging the period cell does not remove this mismatch. Here is the algebraic argument even for a general finite-index sublattice Λ of index N. A character on Λ has N extensions to the original primitive period lattice, differing by the finite characters of the quotient. Fourier diagonalization in the internal coset coordinate writes the enlarged Kasteleyn determinant as the product of N primitive determinants evaluated at those extensions, up to a nonzero monomial gauge. In primitive-coordinate variables this is ∏_χ P(χ_1 z,χ_2 w). Every factor has the same Newton polygon as P. The Newton polygon of a product is the Minkowski sum: for a generic exposing linear functional, the leading monomials of the factors are unique, so their product cannot cancel; continuity extends equality of support functions to every direction. Thus the product has polygon N·Newt(P). Changing to Λ coordinates applies an invertible real linear map (and possibly translation) to the polygon. In particular the number of vertices is unchanged. The same reasoning covers rectangular superperiods, rotated/sheared unimodular period identifications, and Kasteleyn twists (characters only multiply nonzero coefficients by phases).

Therefore every enlarged D period torus has a six-vertex flux polygon while every enlarged T period torus has a four-vertex polygon. No invertible affine change can equate them. This contradicts flux preservation under the proposed local transformation. QED.

## Sign and label boundaries

The argument does not assume matching entropy agrees, does not depend on the specific number of labels representing integer weights, and does not require any prescribed mapping of matching types to parent directions. A disk-supported label lift satisfying classwise replacement only multiplies fixed exterior sectors by its stipulated constant, so the same proof applies. More elaborate decorations that change possible global flux sectors are not mere local replacements in this sense.

Existing K024 adjacent-column swaps are entirely consistent with the obstruction: they commute D and T columns while keeping both numbers fixed, rather than locally converting all D columns into T columns. Their end-band modifications physically replace selected edges and alter weights rather than claim every unweighted D column has the same outside masses as a T column. Also a band wrapping the entire annular circumference is not a contractible disk. Thus the theorem identifies why a standard finite periodic gadget approach cannot upgrade that existing annular correspondence to a full local one.

The source's precise question was broader than the stated class, so this is a structural negative answer to the natural gadget analogue, not a universal impossibility theorem for unrestricted weighted bijections.
