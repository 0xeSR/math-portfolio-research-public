# K120: all finite-prototype geometric divisions with arbitrary rotations have finite Jordan-limit families

This strengthens K120_GEOMETRIC_SUBSTITUTION_HOMOGENIZATION.md by removing its finite actual orientation hypothesis. It retains geometric in-situ polygonal subdivision and mesh refinement, rather than arbitrary purely combinatorial subdivision rules. The new step uses a finite-dimensional rotation-covariant conductivity recurrence and an exact peripheral-spectrum rigidity imposed by the straight polygon edges.

**Theorem.** Let a plane geometric edge-to-edge tiling have finitely many marked polygonal prototile shapes and a fixed similarity-subdivision rule in situ. Tiles and children may be rotated by arbitrary angles; their actual orientations need not form a finite set. Include reflected versions as separate types so that the similarities representing each type are orientation-preserving. Assume iterated subdivisions shrink mesh (for example each child has diameter at most a fixed fraction <1 of its parent). At every generation use the conformal tiling associated to the regular-polygon affine realization as in Kenyon–Stephenson. Then there is a finite integer p (one can take the least common multiple of 1 through the total number E of sides of all reference prototiles) such that along each residue of generations modulo p the normalized quasiconformal tiling maps converge locally uniformly to one plane quasiconformal homeomorphism F_a. Thus every fixed aggregate tile has finitely many possible similarity-shape limits, all genuine Jordan domain closures, explicitly characterized by the limiting conductivity of each recurrent geometric class. If in every recurrent type class the rotation-covariant traceless matrix below has spectral radius strictly less than one, all F_a are identity and the original Euclidean tile shape is the unique limit. In particular a nontrivial rotated pair of the same descendant type in a single recurrent parent at a fixed depth forces this spectral radius condition in its irreducible class.

No arbitrary nongeometric subdivisions, no infinite-type rules, and no universal compact-shape classification outside these geometric hypotheses are claimed. This is a written theorem with classical analytic inputs and a new finite-dimensional geometry argument, not a claim of end-to-end Lean verification or global priority.

## 1. Rotation-covariant finite conductivity recurrence

For each fixed reference prototile P_i choose a piecewise-affine map to its marked regular polygon as in §1 of the companion homogenization note. Transport by the *full* orientation-preserving similarity for each tile, including rotation. Output rotations of the regular polygon do not affect its conductivity field. The global normalized tiling maps F_n are uniformly quasiconformal exactly as before, independent of the number of actual orientations. Their symmetric determinant-one uniformly elliptic conductivity fields are given by the same Beltrami correspondence. When a child of type j is placed as s R_θ P_j+t in the reference parent, its depth-m relative conductivity field is R_θ A_(m,j) R_θ^T in rotated and scaled coordinates. Define the Dirichlet energy matrix Q_(m,i) on reference prototiles by

    ξ^T Q_(m,i) ξ =
      (1/area(P_i)) min_{u−ξ·x∈H¹_0(P_i)} ∫_{P_i} ∇u^T A_(m,i) ∇u.

These are symmetric positive definite with fixed upper/lower ellipticity bounds. Patching child minimizers with boundary value ξ·x as before, applying the orthogonal coordinate change to the gradients, gives the Loewner matrix inequality

    Q_(m+1,i) ≼ Σ_{child occurrences c in i} w_c R_(θ_c) Q_(m,j_c) R_(θ_c)^T,

where w_c>0 is the area fraction of that child, summing to one in each parent. Define L to be this linear weighted rotation operator on tuples of real symmetric 2-by-2 matrices. Let P be the row-stochastic type area matrix P_ij=Σ_{c:j_c=j} w_c.

Write each symmetric matrix uniquely as

    Q = a I + [[b,c],[c,−b]],      z=b+i c.

Conjugation by R_θ leaves a unchanged and multiplies z by exp(2iθ). Thus L decomposes, over real/complex coordinates, into the scalar stochastic operator P on trace/2 and the complex traceless operator C with

    C_ij= Σ_{child c:j_c=j} w_c exp(2i θ_c).

In particular ||C||_(∞→∞)≤1 and |C_ij|≤P_ij. Also L itself is power-bounded in the norm given by maximum matrix operator norm, since orthogonal conjugation preserves that norm and each row is a convex averaging. We analyze only the closed recurrent classes of the finite type graph of P; no primitivity of the overall substitution is assumed.

## 2. Straight sides force all peripheral rotation phases to be roots of unity

Fix a closed irreducible recurrent class J. Restrict P,C,L to J (there are no outgoing child types). Suppose C has eigenvalue λ of modulus one with nonzero complex eigenvector z. Choose i with maximal |z_i|>0. The eigen-equation

    λ z_i = Σ_c w_c exp(2iθ_c) z_(j_c)

and the triangle inequality force equality in the convex averaging of moduli. Therefore each child type of i has the same maximal modulus and all of its complex summands coincide with λ z_i. Strong connectivity propagates this to every state and every child occurrence in J. Consequently all z_i have the same nonzero modulus, and for every occurrence

    exp(2iθ_c) z_(j_c) = λ z_i.

Iterating along any depth-n descendant of type j whose total orientation relative to the reference parent i is Θ yields

    exp(2iΘ) z_j = λ^n z_i.                    (1)

Now fix any straight side of positive length of P_i and denote its unoriented line angle by φ_i (mod π). At every depth n there exists at least one descendant tile with a side lying along a positive-length subsegment of that fixed parent side: the finite polygonal subdivision fills the parent without gaps, and away from its finitely many side vertices its boundary side is covered by collinear descendant polygon edges. Any such descendant has some type j∈J, an indexed reference polygon side e with line angle φ_(j,e), and total orientation Θ satisfying

    exp(2iΘ)=exp(2i(φ_i−φ_(j,e))).

Substitution into (1) shows that for *every* n,

    λ^n ∈ { exp(2i(φ_i−φ_(j,e))) z_j/z_i : j∈J, e a side of P_j }.

The right side is finite, with at most the total number of marked sides of the reference polygons in J. Thus the powers of λ take only finitely many values: λ is a root of unity, with order at most that number. This is the critical geometry constraint; it does not follow from finite types alone without straight boundary sides.

The peripheral eigenvalues of the stochastic P restriction are the usual roots of unity of its period, of order ≤|J|. Therefore for the full finite operator L on the class, every eigenvalue of modulus one is a root of unity of order at most E. Its unit-modulus eigenvalues are semisimple by power-boundedness. Choose p=lcm(1,...,E). Then on every closed recurrent class the powers L^(pm) converge to projection onto its λ^p=1 part. The blocked area matrix B=P^p splits each recurrent class into primitive closed classes, and the corresponding block rotation operator L^p has powers converging on each such closed class. (The powers on a block are the restrictions of the global block-diagonal powers.)

**Rotation-pair corollary.** If in one irreducible recurrent class there are two descendants of the same type j of a fixed parent i at the same subdivision depth n, with orientations differing by an angle not congruent to 0 mod π, then (1) is impossible for any unit-modulus λ. Indeed it would equate the two distinct factors exp(2iΘ) multiplying the same nonzero z_j. Hence ρ(C)<1 on this class.

## 3. Summable deficits yield fixed limiting conductivity matrices

Begin with the geometric tiling after residue a, and apply p-step blocking. Let J be a closed primitive recurrent class of B=P^p. On this class call the p-step rotation operator L_b; as noted above its powers converge, to a projection Π, and its norm remains bounded.

The block-depth Dirichlet matrices satisfy, on J,

    Q_(m+1) = L_b Q_m − Δ_m,      Δ_(m,i) ≽0.

Take a positive stationary area vector π on J. Orthogonal conjugation preserves traces, so

    Σ_i π_i tr Δ_(m,i) =
      Σ_i π_i tr Q_(m,i) − Σ_i π_i tr Q_(m+1,i).

These trace sums telescope to a finite bound because matrices are uniformly positive. Since Δ_(m,i) is positive semidefinite, its operator norm is at most its trace, and π has positive minimum entry. Consequently the entire tuple deficits are summable in norm:

    Σ_m ||Δ_m|| < ∞.

Iterating the displayed recurrence gives

    Q_m = L_b^m Q_0 − Σ_(r=0)^(m−1) L_b^(m−1−r) Δ_r.

The powers of L_b are bounded and converge to Π, so dominated convergence against the summable series gives

    Q_m → Q_∞ = Π Q_0 − Σ_(r≥0) Π Δ_r.

In particular Q_∞ is a fixed point of L_b, and each component Q_i^∞ remains uniformly symmetric positive definite. This proof does not require an a priori homogenization rate or stochastic stationarity.

We next show that this fixed-point relation transports the conductivity exactly along each individual blocked child. Its trace components are fixed by primitive B_J and therefore all have one common value. Its traceless vector is fixed by the corresponding complex rotated averaging. If it is zero then all matrices are the same scalar I multiple. Otherwise the same equality-in-triangle argument as §2 for λ=1 gives equal nonzero moduli and, within each weighted child occurrence of the blocked rule,

    R_θ Q_(j)^∞ R_θ^T = Q_i^∞.                (2)

Thus (2) holds in both cases. In particular deep descendants of a recurrent tile carry the same limiting conductivity when expressed in the fixed physical coordinates of that tile, despite arbitrary rotations. If ρ(C)<1 in the original recurrent class, then the limiting traceless vector is zero on all of its blocked classes.

## 4. Identification of the unique spatial limit and map convergence

All analytic arguments now proceed as in §§3–4 of the finite-oriented homogenization companion, with the only modification being (2). Details:

At any fixed blocked-generation tile t of recurrent type i placed by positive scale and rotation R from P_i, its affine-Dirichlet minimum per area for subsequent depth m is given by ξ^T R Q_(m,i) R^T ξ. Hence by the preceding matrix convergence, any local H-limit coefficient field A_* has affine-Dirichlet minima equal to ξ^T R Q_i^∞ R^T ξ on t. The same constant tensor applies on every further descendant tile within t by iterating (2). At a Lebesgue point inside t, shrinking descendant polygons have area comparable to squared diameter (finitely many reference shapes, arbitrary rotations do not affect this). Use affine upper test and constant-flux lower inequality as in the companion to force

    A_*(x)=R Q_i^∞ R^T

almost everywhere in t. This identifies any H-limit inside every recurrent-type tile at any fixed depth. Almost every spatial point eventually enters a closed recurrent class, since the relative area remaining in transient types in any original tile is the transient probability for the finite blocked area Markov chain, tending to zero. Boundaries have zero area. Because (2) gives consistency across descendants, thus every possible H-limit equals the same piecewise conductivity field almost everywhere. This field is determined from the recurrent reference matrices and the actual rotation of the first recurrent tile containing a typical point.

The sequence of normalized F_m=u_m+i v_m is uniformly plane quasiconformal, with local W^(1,2) bounds from the normal family and image-area estimate. Take a locally uniform subsequential limit F and a further coefficient H-convergent subsequence. The local H-convergence flux property passes the two simultaneous divergence-free relations

    ∇v_m=J A_m∇u_m,      A_m∇v_m=J∇u_m

to their versions with A_* and u,v. Combining gives det A_*=1 almost everywhere, since F is nondegenerate quasiconformal and therefore has positive Jacobian a.e. It follows that every conductivity matrix associated to a recurrent tile of positive area has determinant one. The identified A_* therefore defines one normalized plane Beltrami solution; uniqueness ensures that all locally uniform map subsequential limits coincide. Hence for each residue a the whole blocked sequence converges locally uniformly to a single quasiconformal F_a. For each original tile t the images F_(pm+a)(t) are its conformal aggregates, and converge in Hausdorff metric to F_a(t). These images are all genuine Jordan domain closures and all similarity classes attained by taking their corresponding residues.

If ρ(C)<1 on every original closed recurrent class, each limiting reference matrix is scalar, hence equals I on every visited class by determinant one. Thus A_*=I and F_a is identity for every residue. This yields the stated Euclidean convergence criterion and its rotation-pair sufficient condition. In the absence of this rotation mixing the effective matrices may have nonzero traceless parts and distinct residue limits (the synchronously rotating rectangular example is compatible with the root-of-unity blocking).

## 5. Scope and priority

This completes a finite Jordan-limit classification for geometrically realizable in-situ polygonal substitution tilings with finite reference types and shrinking meshes, including infinitely many orientations, reducible area chains and periodic rotation phases. It substantially broadens the finite-oriented homogenization theorem, while the flat combinatorial theorem covers other types of subdivisions with possible continuum many compact and even Jordan limit shapes. There is no contradiction: the geometric embedding and fixed rectilinear sides used in §2 are essential. The general original K120 question still includes arbitrary non-geometrically-realizable nonflat conformal subdivisions. The source's theorem under dense rotated-pair hypothesis is not contradicted; our rotation-pair spectral criterion establishes an analogous conclusion on recurrent classes by a different proof. Classical Markov/Perron, quasiconformal and H-convergence inputs are used; the straight-side-induced peripheral root-of-unity argument and finite covariance recurrence are proved here. No global novelty claim without further literature comparison.

## 6. Optional strengthening: unchanged tiles require no uniform mesh assumption

The same finite-cluster conclusion holds even if some subdivision types have only one child covering the entire parent, so that mesh refinement need not hold. One modifies the H-limit description only on regions entering a closed all-unary recurrent class. Here “split type” means any type with at least two positive-area children.

On a closed irreducible class containing a split type, relative area along a nested tile address is governed exactly by the finite area chain P. Every split type in the class is visited infinitely often for almost every point of any class tile: from any state there is a uniform positive probability of visiting a chosen split state within a fixed finite number of steps, by finite irreducibility; an iteration of this bound shows the probability of never visiting it again is zero at each starting time. At each such split visit the child's area fraction is at most a fixed r<1, since there are finitely many positive child fractions and none at split types equals one. Therefore nested tile areas tend to zero for almost every point in that class. With finite polygonal reference shapes, diameter squared is bounded by a uniform constant times area, so nested diameters also tend to zero at those points. The identification of the H-limit by Lebesgue differentiation in §4 only needed this almost-everywhere property; no uniform mesh estimate was used elsewhere. It applies just as before on every recurrent tile of a class containing a split, along the blocked residue subsequence.

A closed recurrent class having no split type is deterministic, hence it is a simple cycle of length r on reference types, with each child similarity carrying its polygon onto the parent's entire polygon as a set. All reference polygons in this cycle are similar, with the same number k of actual noncollinear corners. After a full cycle, the composition is an orientation-preserving similarity of the reference polygon onto itself; its area forces scale one, and it is a rotation symmetry of the polygon (or identity). Its order q is at most k, since a nonidentity finite rotation acts freely on every corner not at its rotation center and permutes the k corners. (A nontrivial translation cannot preserve a compact polygon.) Thus rq≤rk≤E. After rq generations the original type and its actual marked placement return exactly, since the composition of similarities is identity. Our p=lcm(1,...,E) is a multiple of rq, so along blocked refinement every such all-unary tile's physical marked placement and conductivity template remain exactly fixed, not merely homogeneous in the limit. Any local H-limit on the tile is this same fixed coefficient template. This direct identification replaces the constant Q_i^∞ description on these nonshrinking regions, where the latter need not apply.

For almost every plane point a recurrent class is eventually entered, as before. On split-containing class regions use the constant transported tensors of §4; on all-unary class regions use the fixed physical coefficient templates just described. These prescriptions are consistent under all later blocked subdivisions and uniquely determine the H-limit almost everywhere. The global uniform quasiconformal compactness and uniqueness argument is unchanged. Thus the finite Jordan-limit family conclusion extends to every finite-prototype in-situ polygonal geometric subdivision, even allowing unchanged tiles and failure of uniform mesh shrinkage. The Euclidean-identity corollary about traceless spectral radius should in this extension also require that the fixed conductivity templates on any all-unary regions equal I almost everywhere (or that such regions have zero area); otherwise such unchanged conformal tiles retain their original nontrivial uniformization.
