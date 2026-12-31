# K081: all-infinity relative and Borel–Moore three-cycle obstruction on the same toric resolutions

The original K081 toric obstruction proved H_3(Y,Z)=0 for a smooth toric resolution Y projective over the affine polygon cone, using its even-dimensional affine-cell filtration. This also excludes repairing the compact three-cycle rank simply by allowing all ordinary noncompact locally finite cycles, or relative cycles against the full boundary at infinity. The assertion concerns these standard homological sectors only; it does not exclude cycles relative to a specifically enriched proper subset of the boundary, differential-cohomological data, smoothing, mirror symmetry, or a different physical category.

**Proposition.** Let Y be the smooth semiprojective toric threefold obtained by a smooth projective toric resolution of a strongly convex affine polygon cone, as in K081. Then

    H_3(Y,Z) = H_3^BM(Y,Z) = H^3(Y,Z) = H_c^3(Y,Z) = 0.

For a compact manifold with boundary W whose interior is identified with Y, or a sufficiently large compact truncation W with inclusion of its interior a homotopy equivalence to Y, one also has

    H_3(W,∂W;Z) = 0.

In particular the standard absolute, full-boundary relative, Borel–Moore, and their mixed period lattices in degree three have zero rank. They cannot reproduce the rank-2g nondegenerate dimer phase lattice for polygons of g>0 interior lattice points.

**Proof.** Use the Bialynicki-Birula affine attracting-set filtration for the semiprojective toric resolution as constructed in the prior K081 manuscript. It is a finite filtration by closed subsets with successive differences finite disjoint unions of complex affine spaces. This property also follows from Hausel–Sturmfels, *Toric hyperkähler varieties*, §2, for semiprojective toric varieties.

The compactly supported integral cohomology of C^k is Z in degree 2k and zero in all other degrees. By induction on this filtration, the compactly supported long exact sequence of a closed subset and its open complement then implies all odd cohomology H_c^{odd}(Y,Z) vanishes. In each even degree the sequence reduces to a short exact sequence with both end groups free abelian of finite rank; such a sequence splits as abelian groups, so H_c^{even}(Y,Z) is free as well. These conclusions do not require choosing a canonical splitting.

The smooth complex threefold is an orientable real six-manifold. Poincaré duality with compact supports gives H_i(Y,Z)≅H_c^{6−i}(Y,Z), so its odd homology vanishes and even homology is free. In particular H_3(Y)=0 and H_2(Y) is free. The universal coefficient exact sequence in degree three now gives H^3(Y,Z)=0, since Ext^1(H_2(Y),Z)=0 and Hom(H_3(Y),Z)=0. Poincaré duality for locally finite (Borel–Moore) homology gives H_3^BM(Y,Z)≅H^{6−3}(Y,Z)=0.

For a compact truncation W of the stated type, H^3(W,Z)=H^3(Y,Z)=0 by the homotopy equivalence. Poincaré–Lefschetz duality H_3(W,∂W;Z)≅H^3(W,Z) gives the relative assertion. More intrinsically, using full complement at infinity as the relative boundary produces the Borel–Moore group just computed.

Thus even adding every locally finite three-cycle as an allowable charge class in the usual topological sense leaves the same rank-zero obstruction, independent of the choice of compact-support or ordinary cohomological convention. This does not settle physical IIB boundary data outside those homology groups.

Written argument using the previously specified toric affine-cell filtration and standard duality/UCT; not an independent full IIB proof, and no fresh principal Lean claim.
