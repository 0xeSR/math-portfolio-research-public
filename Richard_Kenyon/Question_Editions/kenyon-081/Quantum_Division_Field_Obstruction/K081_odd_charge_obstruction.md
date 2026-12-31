# K081 — odd homology and complex K-theory obstruction including natural noncompact/relative charges

This supplements the prior K081 compact-three-cycle obstruction for **smooth semiprojective toric resolutions** of the affine height-one cone, and for smooth toric canonical-bundle total spaces. The previous proof H_3(Y,Z)=0 leaves open whether ordinary noncompact closed cycles or cycles relative to the toric end could restore the missing charge lattice. The precise topological groups below also vanish.

## Statement

Let Y be a smooth toric resolution projective over the affine height-one cone of a two-dimensional Newton polygon (as in the prior K081 manuscript). Then:

1. Both ordinary integral homology/cohomology and compactly supported cohomology of Y are torsionfree and concentrated in even degrees. Therefore Borel–Moore integral homology is also torsionfree and concentrated in even degrees, in particular H_3^BM(Y,Z)=0.
2. For a sufficiently large smooth compact truncation W of the end of Y, both H_3(W,Z) and H_3(W,∂W;Z) vanish.
3. Ordinary complex topological K^1(Y) and compactly supported K^1_c(Y) vanish, as does K^1(W,∂W). The even groups are free abelian of finite rank.

Thus even if one replaces compact three-cycles by locally finite closed three-cycles, end-relative three-cycles, or the corresponding odd topological K-charge groups, the specified smooth toric space cannot supply a nonzero rank-2g electromagnetic pairing for a polygon with g>0 interior points. This is a topological assertion, not an exhaustive physics theorem.

## Proof

The preceding K081 semiprojective attracting-cell argument (Hausel–Sturmfels even affine stratification) gives a finite filtration by closed sets whose successive differences are finite disjoint unions of affine spaces C^d. Integral compactly supported cohomology of each C^d is Z in the single even degree 2d and zero otherwise; the long exact sequence of open complement/closed subset inductively shows H_c^odd(Y)=0, all even groups free abelian (extensions split over Z). These statements hold with all odd degrees, not only degree 3.

Y is a smooth complex threefold and hence an oriented real six-manifold. Poincare duality identifies H_i(Y,Z) with H_c^(6−i)(Y,Z), proving even free ordinary homology. Universal coefficients then gives even free ordinary cohomology. Duality for locally finite chains identifies H_i^BM(Y,Z) with H^(6−i)(Y,Z), proving 1.

For a smooth compact truncation, take the proper projection Y→Y₀ and embed the affine cone Y₀ as a closed algebraic set in a C^N. The pullback of squared ambient norm is a smooth semialgebraic proper function ρ:Y→R_+. Smoothness follows by restriction of the ambient polynomial function and smoothness of the source Y, even though Y₀ may be singular; properness follows from proper projection. Its critical values form a semialgebraic subset of R by Tarski–Seidenberg, and a measure-zero set by Sard's theorem, hence a finite set. Choose a large regular level R beyond every critical value. Then W={ρ≤R} is a smooth compact manifold with boundary. The vector field ∇ρ/|∇ρ|² on the outer region gives a product collar ∂W×[R,∞): the finite-level flows exist because every finite closed shell is compact, and ρ advances at unit speed. Hence Y deformation retracts onto W, and its end-relative group is the ordinary relative group of this truncation. Poincare–Lefschetz duality gives

    H_3(W,∂W;Z) ≅ H^3(W;Z) ≅ H^3(Y;Z) = 0,

and H_3(W)=H_3(Y)=0. The same parity conclusion holds for all odd-degree relative groups.

For compactly supported complex topological K-theory use the same finite cell filtration, now with the six-term exact sequence for the C*-algebra short exact sequence of an open complement and closed subset. Bott periodicity gives K^1_c(C^d)=0, K^0_c(C^d)=Z. Inductively all odd compactly supported groups vanish and the even ones are finite free abelian: the even sequence is short exact with free outer groups and splits at the level of abelian groups.

W is a compact smooth manifold with boundary and has finite CW type, as does Y by the retraction just proved. The ordinary Atiyah–Hirzebruch spectral sequence for complex K-theory has E₂^{p,q}=H^p(Y;K^q(point)), with K^q(point)=Z for even q and 0 for odd q. Both p and q must be even by the first part. Every differential has at least one endpoint outside this even-even grid: d_r changes p by r and q by 1−r. Thus it collapses, and any extension at the associated graded involves only free abelian groups in even total degree. Hence K^1(Y)=0 and K^0(Y) is free abelian. Finally K^1(W,∂W)=K^1_c(int W)=0 since compressing the infinite product collar shows int W is diffeomorphic to Y (or directly apply the relative AHSS using the even relative cohomology).

A smooth projective toric surface S likewise has a finite even attracting-cell filtration. Its canonical total line bundle Y=Tot K_S retracts to S; the complex Thom isomorphism gives the compactly supported parity conclusions, and Poincare/Borel–Moore and relative parity follow identically (truncate the line bundle by a disk bundle). Thus the obstruction also covers the literal canonical-bundle version of the source construction in all smooth projective toric-surface cases.

## Boundaries and attribution

Ordinary compact three-cycle charges and locally finite/end-relative charges are different mathematical choices; the proof shows each of these natural odd topological groups vanishes. One should not silently equate these groups with every possible charge sector of string theory, which may use a mirror smoothing, brane categories/twists, nontrivial relative subvarieties not simply the end, extra background data, or other enrichments. For the singular affine cone itself, ordinary contraction shows odd ordinary homology vanishes, but this note does **not** infer even Borel–Moore parity or smooth-manifold duality at its singularities. For the mirror hypersurface uv=P, the nonzero compact/face lattice is a different geometry (see K081). Thus the explicit topological obstruction extends the covered natural interpretations but remains conditional on the chosen physical/topological model.

Classical inputs: Hausel–Sturmfels semiprojective toric affine-cell decomposition (as cited in the prior K081 proof), integral Poincare and Poincare–Lefschetz duality, semialgebraic Sard/Tarski–Seidenberg, Bott periodicity and the Atiyah–Hirzebruch spectral sequence. This is an elementary synthesis/application, not a priority claim about toric K-theory. No end-to-end Lean formalization.
