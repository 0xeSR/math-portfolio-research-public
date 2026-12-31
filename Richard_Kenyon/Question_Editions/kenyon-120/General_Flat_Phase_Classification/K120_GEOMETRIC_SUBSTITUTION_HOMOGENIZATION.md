# K120: finite oriented geometric subdivisions have finitely many Jordan shape limits

This is a separate mechanism from the flat-grid classification. It concerns geometric in-situ substitutions whose associated conformal tilings need not themselves be flat, and gives deterministic quasiconformal homogenization without the special dense rotated-pair hypothesis in Kenyon–Stephenson. It does not assume stochastic stationarity, periodicity, unique ergodicity, or a fixed-point infinite tiling.

**Theorem.** Let `T` be an edge-to-edge in-situ polygonal geometric subdivision tiling of the plane with finitely many *actual oriented* prototile types, so that every occurrence of a given oriented type is a translate and positive scalar multiple of its reference polygon, and all subdivision rules respect this identification. Include reflected/oriented variants in the finite type list as necessary. Assume every child is strictly smaller in linear scale than its parent (so the finite collection of scale factors gives uniform geometric mesh refinement). At each generation form the associated affine and conformal tilings by replacing geometric polygons by regular Euclidean polygons with unit side lengths, gluing corresponding edges, then conformally uniformizing the plane, exactly as in the source paper.

Let P denote the finite row-stochastic area-transition matrix whose i,j entry is the area fraction of type-j children in the subdivision of type i, using the actual oriented types. Let p be a common multiple of the periods of all closed recurrent classes of P. Along each residue class of generations modulo p, the normalized conformal uniformization maps converge locally uniformly to a single global quasiconformal homeomorphism F_a, determined by the conductivities of the recurrent area classes as below. In particular every fixed aggregate tile has at most p compact shape limits, all genuine Jordan domains, and these are exactly the similarities of the images F_a(t) of its original geometric tile t. If P is primitive, there is a unique globally affine limit F, not necessarily a Euclidean similarity; its matrix is explicitly characterized by a common 2-by-2 effective conductivity tensor. No arbitrary nongeometric or infinitely many oriented-type claim is made.

The source [Kenyon–Stephenson, arXiv:1703.04371v1](https://arxiv.org/abs/1703.04371v1), Thm 5.1 and proof, obtains the original Euclidean tile as limit under a dense rotated-congruent-pair hypothesis; the present theorem removes that hypothesis for the finite-oriented class, but the limit can be affine rather than Euclidean. Question 3 is still broader (general combinatorial subdivision tilings, possibly without any geometric in-situ realization). The classical H-convergence and normalized quasiconformal compactness theorems are used.

## 1. Conductivity coefficients for the conformal uniformizations

Choose, once for each oriented prototile, a finite piecewise-affine orientation-preserving homeomorphism to its regular polygon, affine on its boundary edges. This is achieved by compatible triangulations of the two polygons (as in source Lemma 6.1). Transfer these maps to every tile by the positive scale and translation. Because each shared edge is mapped linearly to the glued affine edge, they assemble to a tiling homeomorphism from the in-situ geometric tiling at generation n to its affine complex of regular polygons, whose conformal uniformization is denoted by F_n after composing the two maps. All local affine distortions belong to a fixed finite set up to similarities. Thus one common K bounds the quasiconformal dilatations of all F_n, as in the source. The affine complex is conformally a plane, not disk, since it is quasiconformally homeomorphic to the plane. Normalize two fixed distinct marked corners to 0 and 1, and infinity to infinity.

On each geometric tile the Beltrami coefficient μ_n is the one of its chosen piecewise-affine map; the conformal uniformization is a postcomposition, so does not change it. These coefficients have a uniform absolute bound k<1, and their templates on any positive-scaled translate of the same oriented type agree in rescaled coordinates. Define the standard conductivity matrix

    A_n = (1−|μ_n|²)^(-1)
          [[ |1−μ_n|², -2 Im μ_n ],
           [ -2 Im μ_n, |1+μ_n|² ]].

This is measurable, symmetric uniformly elliptic and of determinant one, with eigenvalues bounded above and below by constants depending only on k. Write F_n=u_n+i v_n; the Beltrami equation is equivalent to

    ∇v_n = J A_n ∇u_n,     J=[[0,-1],[1,0]].

Since A_n J A_n = J for a symmetric 2-by-2 determinant-one matrix, also A_n∇v_n=J∇u_n. Both u_n,v_n solve div(A_n∇w)=0 in distributions. This relation remains valid across original triangle and tile boundaries by the global quasiconformal solution.

## 2. A finite-state monotonicity mechanism for Dirichlet energies

Fix one residue a mod p and begin with the geometric tiling at generation a, applying the p-step subdivision repeatedly. Its area matrix is P^p, denoted B here; each closed recurrent class of B is primitive. Use the blocked subdivision throughout the next sections, and let A_m denote its actual conductivity field at blocked generation m.

For a reference polygon P_i (notation distinguished from the area matrix), let A_{m,i} be the coefficient field on that polygon after m blocked subdivisions. For ξ∈R² define

    q_{m,i}(ξ)= (1/area(P_i)) min_{w−ξ·x∈H^1_0(P_i)}
                         ∫_{P_i} ∇w^T A_{m,i} ∇w.

The minimizer exists uniquely by uniform ellipticity; the energy is quadratic in ξ by linearity of the Dirichlet solution. It satisfies λ|ξ|²≤q_{m,i}(ξ)≤Λ|ξ|²: upper follows from affine test, lower from ellipticity and average gradient ξ.

On the child tiles of P_i, patch the individual affine-boundary minimizers for m further blocked subdivisions, so each has boundary value ξ·x on its child. Their traces agree on seams; the patched H¹ function is an admissible global trial. On a positive-scaled translate of a reference tile, conductivity agrees after change of variables, and the minimal energy per unit area with gradient ξ is unchanged. Therefore, componentwise in the finite vector of types,

    q_{m+1}(ξ) ≤ B q_m(ξ).

For a closed irreducible primitive class C of B, restrict this inequality to C, which has no outgoing transitions. Let π be the positive stationary probability on C and B_C the corresponding stochastic matrix. Put δ_m=B_C q_m−q_{m+1}≥0. Then π·q_m is nonincreasing and bounded below, so converges to some s_C(ξ); π·δ_m→0, hence every coordinate of δ_m tends to zero. Iterating the equality over k steps gives

    q_{m+k}=B_C^k q_m−Σ_{j=0}^{k−1} B_C^(k−1−j) δ_(m+j).

For fixed k the error tends to zero with m. Since B_C^k→1 π as k→∞ and q_m is uniformly bounded, this implies every coordinate q_{m,i}(ξ)→s_C(ξ) for i∈C: first choose k with small mixing error, then take m→∞. As q_{m,i} are uniformly positive-definite quadratic forms, convergence on e1,e2,e1+e2 specifies a single symmetric positive definite matrix Q_C such that

    q_{m,i}(ξ)→ξ^T Q_C ξ  for every i∈C, ξ∈R².

No stochastic or spatial ergodic theorem enters this finite-state variational argument. It holds for any primitive recurrent type class, regardless of placement/order of the children within polygons.

## 3. Identification of the unique spatial H-limit

We use the classical compactness and flux-characterization theorem of Murat and Tartar for H-convergence of uniformly elliptic matrices (G-convergence in the symmetric case). In the form used here: after passage to a subsequence there is a symmetric uniformly elliptic local H-limit A_*(x); if w_m⇀w weakly H¹ on a bounded domain and div(A_m∇w_m) is strongly compact in H^(-1), then A_m∇w_m⇀ A_*∇w locally weak L². This follows from the standard local/oscillating-test-function characterization. For affine-Dirichlet solutions on a bounded Lipschitz domain, their limit solves the corresponding A_* problem, and the total minimum energies converge: indeed test with w_m−ξ·x to write their energy exactly as ∫(A_m∇w_m)·ξ, which converges by weak flux convergence (boundedness gives global weak subsequence flux, with its uniquely identified local limit). Classical references for H-convergence compactness, locality, and flux identification: Murat–Tartar, *H-convergence* (in *Topics in the Mathematical Modelling of Composite Materials*, 1997); Tartar, *The General Theory of Homogenization* (Springer, 2009); also [Tartar CIMET lecture notes, Proposition 9 and locality](https://www.math.cmu.edu/~tblass/CNA-PIRE/Tartar-1998CIMETroia.pdf). For the entire plane, take compactness on an increasing sequence of balls and use locality to get a consistent diagonal subsequence.

Fix any local H-limit of a subsequence of blocked coefficient fields A_m. For any tile t of any fixed blocked generation k whose oriented type i belongs to closed class C, every later blocked refinement inside t is a positive-scaled translate of the reference m−k refinement of P_i. Its affine-Dirichlet energy per unit area is therefore exactly q_(m−k,i)(ξ). Combining the limit in §2 with the H-convergence energy property gives

    (1/area(t)) min_{w−ξ·x∈H¹_0(t)} ∫_t ∇w^T A_*(x)∇w
        = ξ^T Q_C ξ.

All further descendant tiles inside t remain in C, so this energy identity holds on every such tile, simultaneously for every fixed depth (a countable set of polygons).

At a Lebesgue point x of A_* in the interior of t, outside all subdivision boundaries, let t_j be the nested descendant polygons containing x. Their diameters tend to zero by the strict finite-scale refinement, and their areas are bounded below by a fixed positive constant times diameter squared (finitely many reference shapes). Hence the average of |A_*(y)−A_*(x)| over t_j tends to zero by ordinary Lebesgue differentiation in an enclosing ball. The same holds for the inverses by uniform ellipticity. Put A0=A_*(x). The normalized Dirichlet minimum on t_j tends to ξ^T A0 ξ by the following elementary squeeze: the affine trial gives the upper bound ξ^T avg(A_*) ξ, and for every admissible w use

    ∇w^T A_* ∇w ≥ 2 q·∇w − q^T A_*^(-1) q

with the constant vector q=A0ξ. The average gradient is ξ, so the normalized lower bound tends to 2q·ξ−q^T A0^(-1)q=ξ^T A0ξ. Since each minimum equals ξ^T Q_Cξ, evaluating on three fixed vectors gives A_*(x)=Q_C almost everywhere in t.

It remains to ensure recurrent-type tiles cover almost all points. Starting in any fixed base tile, the relative area of subtiles with types in the transient states after k blocked steps is exactly the k-step probability of still being transient in the finite chain B. This tends to zero (indeed exponentially after a suitable fixed number of steps, since each transient state has some fixed positive chance of reaching a closed class). After a point enters a closed recurrent class it remains there in every later blocked refinement. Boundaries form a countable union of zero-area polygonal edges. Therefore almost every point of each base tile, and hence of the plane, lies in some finite-depth blocked tile of a closed recurrent class. Define C(x) to be that eventual class. The previous paragraph proves

    A_*(x) = Q_(C(x))  almost everywhere.

This uniquely identifies every subsequential local H-limit, entirely from the fixed geometric subdivision and its class Dirichlet energies. The actual layout of the class regions can be nonperiodic or complicated, but they are predetermined up to null sets. In the primitive case there is one class and A_* is a spatially constant matrix.

## 4. Convergence of the conformal maps and Jordan aggregate shapes

The normalized plane K-quasiconformal maps F_m form a compact family locally uniformly (fixing 0,1,∞); every subsequence has a further locally uniform limit F which is again a normalized K-quasiconformal homeomorphism. On each compact disk their W^(1,2) norms are bounded: the squared gradient is bounded a.e. by a K-dependent multiple of the Jacobian, whose integral is the area of the image disk; the image is bounded by the normalized compact-family estimates. Thus u_m,v_m converge weakly in H¹ locally after passing further, with locally uniform limits u,v.

Along a further H-convergent subsequence of the coefficient fields, use the identified A_* and the local flux characterization on both equations div(A_m∇u_m)=div(A_m∇v_m)=0. Passing to the limit in the two first-order relations from §1 yields

    ∇v = J A_*∇u,    A_*∇v=J∇u.

For any symmetric real 2-by-2 matrix A, A J A=(det A)J. Combining these relations gives (det A_*−1)∇u=0 almost everywhere. The normalized K-quasiconformal limit has positive Jacobian almost everywhere (standard nonsingular-Jacobian fact for planar quasiconformal homeomorphisms), hence its first row gradient is nonzero almost everywhere. Therefore det A_*=1 a.e. In particular Q_C has determinant one for every class occurring on positive area; unused classes may simply be omitted.

The first relation is now exactly the Beltrami equation for the unique coefficient corresponding to the symmetric positive-definite determinant-one field A_*(x), with an absolute bound <1 from uniform ellipticity. The global normalized solution of this equation is unique: any two orientation-preserving normalized solutions differ by a conformal plane homeomorphism fixing 0,1,∞, hence coincide (measurable Riemann mapping theorem and uniqueness). As A_* was uniquely identified independently of any extracted subsequence, all locally uniform cluster limits of F_m are this F_a. Compactness then gives convergence of the full blocked residue sequence.

If the type chain is primitive, A_*=Q is constant. The normalized Beltrami solution is affine. In coordinates 0,1 the formula from ∇v=JQ∇u is

    F(x+iy) = x−(Q_12/Q_22)y + i y/Q_22,

where det Q=1; this is the unique orientation-preserving real-linear solution fixing 0 and 1. This also shows that one cannot conclude Euclidean shape equality in the absence of an orientation mixing condition forcing Q=I. For example a nonsquare rectangular tile with its 2-by-2 similar rectangular subdivision and fixed orientation has exactly one oriented type and constant affine conductivity from its rectangular-to-square map; all conformal n-aggregates are square, not the original nonsquare rectangle.

For any fixed geometric tile t (including one at an earlier fixed generation), all sufficiently late conformal aggregate regions are precisely F_n(t), since subdivisions in situ partition t and F_n is tilewise the corresponding conformal tiling map. Uniform convergence on compact t gives Hausdorff convergence to F_a(t) along each residue. Each F_a is a homeomorphism, so every F_a(t) is a closed Jordan domain, not a segment or a pathological compact set. There are at most p such similarity classes, and all are attained along their respective residues. This proves the theorem.

## 5. Relation to the other K120 results and novelty

The theorem is a genuine convergence classification for the geometrically realizable finite-oriented class, including nonflat affine/conformal tilings and reducible/periodic type substitutions. It allows arbitrary placements of children within reference polygons as long as they are positive-scaled translates of finitely many oriented types and the geometric subdivision is in situ. It does not resolve whether an arbitrary finite combinatorial subdivision admits a geometric realization, or handle arbitrary nongeometric conformal subdivision dynamics. The flat-grid companion theorems allow many rules that have no such in-situ geometric realization; in particular their continuum Jordan families do not conflict with this finite-cluster result.

The ingredients (quasiconformal tiling maps as in Kenyon–Stephenson, anisotropic Beltrami/conductivity equivalence, H-convergence, finite Markov chains) are classical. The specific deterministic proof uses area-chain Dirichlet-energy monotonicity followed by identification of the H-limit on nested polygons, and yields an affine limit in the primitive case and finitely many Jordan limits otherwise without a dense rotated-pair assumption. A targeted search for shape convergence plus homogenization did not establish an identical prior theorem, but no global novelty assertion is made. Related homogenization work on quasicrystalline materials and random quasiconformal maps has different hypotheses (e.g. [Homogenization of iterated singular integrals with applications to random quasiconformal maps, arXiv:2006.11602](https://arxiv.org/abs/2006.11602)); none of their stochastic assumptions are used here. This is a written proof using accepted analytic inputs, not a new full Lean formalization.

## 6. A simple sufficient criterion for the original Euclidean shapes

Suppose a closed primitive oriented-type class C contains two reference types which are rotated copies of the same marked geometric prototile, with rotation R not equal to ±I, and whose entire subdivision templates are correspondingly rotated (as for the oriented variants of one standard geometric substitution rule). Choose their reference piecewise-affine maps covariantly under this rotation, up to an output similarity of the regular polygon. Then their depth-m conductivity templates are conjugated by R under the coordinate change, and their affine-Dirichlet forms satisfy q_(m,j)(ξ)=q_(m,i)(R^T ξ). Passing to the common primitive-class limit gives Q_C=R Q_C R^T. Since Q_C is real symmetric, invariance under a plane rotation not ±I forces its two eigenvalues equal (otherwise its two distinct eigenlines would have to be individually preserved by R, impossible). With det Q_C=1 and positivity this yields Q_C=I. Thus for a primitive finite-oriented type chain, a corresponding nontrivial rotation pair within the class recovers the original Euclidean tile limits. More generally if every recurrent class visited on positive area satisfies this criterion (for each blocked class), all limiting conductivity fields equal I, so all normalized F_a are the identity and the full sequence converges to the original Euclidean tile. This is a finite-state variational analogue of the source's geometric rotated-pair rigidity argument, with different explicit hypotheses.
