# K069: unweighted asymmetric rational hole and exact irrational-filling obstruction criterion

This is a reduction of the unresolved unweighted rational-polygon arithmetic step, **not** a proof that any particular unweighted rational polygon has irrational filling. It uses only the actual unweighted hole geometry, with no weight tuning.

## 1. Exact unweighted geometric family

Start from the fixed exact rhombic-hole polygon of K069/main.tex: m=Kn, outer region [-B,A]^2∩{|x−y|≤B}, A=2m−n, B=2m+n. Translate the hole [-m−n,−n]×[−n,m−n] by (a,a), where a=αm for fixed rational α sufficiently small in modulus and admissible n so a∈Z. All weights remain one. The cut y−x=m, forced blocks U=[1−m,0], V=[3m+1,4m] and site range [1,3m] are unchanged; only hole block H=[m+a+1,2m+a] is shifted. For the same exact reason as in the original enumeration, imposing the consecutive hole section sites forces the rhombus, and the unrestricted unweighted tilings sum over X of cardinality n in S=[1,m+a]∪[2m+a+1,3m]. Their section weight is

    Δ(X)^2 ∏_{ℓ∈X} [∏_{u∈U}(ℓ−u) ∏_{v∈V}(v−ℓ) ∏_{h∈H}(ℓ−h)^2],

up to one positive factor independent of X (the fixed-block Vandermonde terms divided by the two fixed trapezoid D factors). No exact value of that constant is needed for the filling analysis. Midpoint rescaling gives the unnormalized equilibrium mass τ=1/K with energy

    E(σ)=∬ log|x−y|dσ(x)dσ(y)−∫ Q_α(x)dσ(x),
    Q_α(x)=−∫_{−1}^0 log|x−s|ds−∫_3^4 log|x−s|ds−2∫_{1+α}^{2+α}log|x−s|ds.

The allowed union is [0,1+α]∪[2+α,3]. At α=0 there are two separated nondegenerate wells as in the original symmetric calculation. For all sufficiently small |α| and sufficiently large fixed K, the unconstrained equilibrium is regular, with one strictly interior soft-edge band in each allowed segment and positive mass in both. The proof is the same low-density/strict-convexity argument in K069_aperiodic_weighted_exact_polygon.md §3: continuity of the equilibrium around α=0 (one can affinely identify the moving segments with fixed ones), cross-well derivative O(1/K), and the analytic one-band equilibrium equations. The soft-band densities are O(√τ) uniformly and in particular less than one, so the lattice upper-density constraint is inactive. The exponential midpoint Gram quadrature and Borot–Guionnet continuous multicut theorem similarly apply near α=0, with aperiodicity if the filling below is proved irrational. None of these analytic steps itself establishes the arithmetic claim.

## 2. Exact genus-one spectral curve mechanism

Let the two band intervals be [a₁,b₁] and [a₂,b₂], with b₁<a₂. Let

    G(z)=∫ dσ(x)/(z−x),    Y(z)=exp G(z),
    R(z)= z/(z+1) · (z−4)/(z−3) · ((z−2−α)/(z−1−α))².

On the allowed interiors, Q_α′=log R using the positive real branch. The Euler equality on each band implies G_++G_−=Q_α′, hence Y_+Y_−=R. Therefore S(z)=Y(z)+R(z)/Y(z) has no jump across either band. The regular soft edges are removable singularities; at the six external charge endpoints, Y on its first sheet is holomorphic nonzero because all these endpoints lie strictly outside the support. Thus S is rational with poles only at −1,3,1+α, with respective orders at most 1,1,2. At infinity Y=1+τ/z+O(z^−2), R=1−4/z+O(z^−2), so S→2. Put D(z)=(z+1)(z−3)(z−1−α)^2 and N(z)=z(z−4)(z−2−α)^2. There is a degree-four polynomial P(z) with S=P/D. The two sheets satisfy

    D Y² − P Y + N=0,

and the discriminant P²−4DN has degree six (the degree-eight and degree-seven coefficients cancel; the leading nonzero degree-six coefficient is (2τ+4)^2). Its four simple roots are exactly the regular soft edges: on the normalized double cover there are exactly four ramification points, since both analytic branches are explicit on the complement of the bands, and at each regular band edge the Cauchy transform has a nonzero square-root term. The remaining degree-two factor has exactly one double root: the four band-edge roots are simple, the discriminant has nonzero degree-six leading coefficient, and every other zero has even multiplicity because there are no other ramification points. Thus the normalized compact curve C has genus one, and z,Y are meromorphic functions there. The involution ι exchanges the two values Y and R/Y.

Define χ=Y²/R and the meromorphic differential

    Ω=z d log χ.

It is odd under ι. On the first sheet its finite poles can occur only at the six external charge endpoints of R, and the residues there are −x·ord_x(R), rational because α is rational. The pole at x=0 may be removable by the prefactor z; this is harmless. The second-sheet residues are the opposites. At the first-sheet infinity, χ=1+(2τ+4)/z+O(z^−2), so Ω has residue 2τ+4; the opposite sheet has residue −(2τ+4). All poles are simple, and all residues rational. At the four regular band edges χ=1, so Ω is regular in the square-root coordinate. At any extraneous even discriminant zero, χ and Y are locally analytic on each normalized sheet, with neither zero nor pole (unless that point is an already listed charge endpoint); no additional poles occur.

## 3. Rational filling if and only if an exact meromorphic logarithmic primitive exists

Write p=σ([a₁,b₁]), so the desired normalized filling is ε=p/τ. Because τ is positive rational, rationality of ε and p is equivalent.

Let A be the usual A-cycle around the left band on the first sheet, oriented counterclockwise in z. It can avoid every external charge endpoint. Then

    ∮_A Ω = ∮_A z (2dG−dlog R) = −2∮_A G dz = −4π i p.          (1)

Here integration by parts is legitimate because G is a single-valued Cauchy transform on the contour, and z dlog R has no enclosed poles. The second equality is the elementary Cauchy-transform contour mass identity. The sign choice of A is immaterial for rationality.

For a B-cycle, travel on the first sheet from b₁ to a₂ close to the real gap, taking arbitrarily small semicircular detours around the two hole charge endpoints 1+α,2+α, and return along the involuted path on the other sheet. This intersects A once in the standard double-cover topology (minor endpoint perturbations make the intersections transverse). Its period is twice the first-sheet integral because both orientation and Ω change sign on the return. On the real gap away from the two punctures, G is real and R is positive (the hole factor is squared), so H=log χ=2G−log R is real. At both band endpoints H=0, by the Euler derivative condition. Each puncture is at a rational coordinate and its Ω residue is rational, so each small detour contributes purely imaginary ±iπ times that residue in the limit. The remaining real integrals may be interpreted as symmetric principal values. Integration by parts gives their combined real part as

    Re ∫_{b₁}^{a₂} Ω = −∫_{b₁}^{a₂} (2G(x)−log R(x)) dx.

Indeed endpoint terms vanish, and the paired truncation boundary terms at a puncture cancel up to O(ε|log ε|). The logarithmic singularities in the last integral are integrable. The right side is the negative difference of the equilibrium effective potential at a₂ and b₁: on the whole gap the external potential is continuous and piecewise differentiable with derivative log R, while the Cauchy-transform term is regular. At the unconstrained optimum the Euler constants on the two positive-mass bands agree. Consequently the real part is zero, and

    ∮_B Ω ∈ 2π i Q.                                           (2)

The rational factor arises from the rational finite residues and the doubling of the ±iπ detours. Changing paths by puncture loops or A-cycles does not affect the assertion needed here when p is rational; the displayed B path is the explicit representative with (2).

**Criterion.** The filling ε is rational if and only if there exists an integer L≥1 and a nonzero meromorphic function F on the compact genus-one curve C such that

    d log F = L Ω = L z d log χ.                               (3)

If ε is rational, choose L clearing denominators of all rational residues and of the periods (1),(2) divided by 2π i. The fundamental group of the punctured genus-one surface has abelian periods generated by A, B, and small puncture loops. Therefore exp(∫ LΩ) is single-valued and nonzero away from the poles of Ω, and extends meromorphically across them because L times each simple-pole residue is integral. This yields F. Conversely if (3) holds, its period around A is 2π i times an integer, and (1) implies p is rational. Additionally F·(F∘ι) is constant, since its logarithmic derivative vanishes. Thus (3) is an explicit logarithmic-primitive/Pell–Abel-type constraint on the spectral elliptic curve with known rational residue coordinates.

A proof that no such meromorphic F exists for even one admissible rational α (and fixed large K) would finish the unweighted irrational filling step. The criterion does not itself prove nonexistence: the spectral modulus is selected by the free-gap Euler condition, and generic irrationality for real α cannot establish irrationality on the countable rational-parameter set. The symmetric α=0 case has p=τ/2 and does admit such a primitive. No unsupported assertion that all asymmetric rational α have irrational filling or that the curve is necessarily non-torsion is made.
