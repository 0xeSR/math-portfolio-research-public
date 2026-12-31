# K081: fixed-boundary mirror-period tori differ from the full spectral Jacobians in every positive even genus

**Theorem.** For every odd integer D>=3 there is a two-dimensional Newton polygon N of genus g=D−1 (all positive even genera) and a fixed boundary-coefficient choice for which a one-parameter subfamily of smooth nondegenerate spectral curves has the following property: for every transcendental complex parameter a (in particular, all but countably many a), its compact mirror-three-cycle period torus is an abelian variety cyclically isogenous to its spectral Jacobian with degree D, but is not isomorphic to that Jacobian, even as an unpolarized complex torus. In particular no birational equivalence of these abelian fibers exists over the same spectral data. The result strengthens the prior genus-one example to an infinite sequence of genera under the compact-cycle interpretation used in K081.

The period-torus identification uses the integral lattice comparison of K081 (theorem on index of primitive normals), already present in the portfolio. No new claim of a full physical IIB construction is made; the obstruction concerns precisely this compact mirror period lattice and full spectral Jacobian, not an enriched charge-lattice choice.

Source: Goncharov–Kenyon, *Dimers and cluster integrable systems*, [arXiv:1107.5588](https://arxiv.org/pdf/1107.5588), §1.6, asks whether the integrable system assigned through a toric Calabi–Yau and type-IIB compactification is the dimer one, including quantum structure. The proposed canonical total-space / cone and compact-period interpretations have separate prior obstructions. Here we prove a new higher-genus failure of even *unpolarized isomorphism* after taking the mirror with the specified compact-period convention.

## 1. Polygon and genuinely fixed boundary data

Let

    N_D = conv{(0,0),(0,1),(D,-1),(D,0)}.

It is the parallelogram spanned by v=(0,1), w=(D,-1). Its area is D, all four edge vectors are primitive, and the lattice count on the boundary is 4. Its interior lattice points are precisely (j,0), 1<=j<=D−1, giving genus g=D−1 by Pick's theorem. The primitive inward normals generate a rank-two sublattice of index D: a fixed lattice quarter-turn takes the primitive edge vectors v,w to the primitive normals up to sign, and |det(v,w)|=D.

Take the rational constant

    c_0 = 1/(100D)^3

and consider the family of Laurent polynomials

    P_a(x,y) = y + x^D / y + p_a(x),
    p_a(x) = x^D + a x + c_0.

The four boundary coefficients at the vertices of N_D are all nonzero and fixed, while only the coefficient at the interior point (1,0) varies. All boundary face polynomials are binomials on primitive edges, hence are nondegenerate. Completing the square in y gives the hyperelliptic affine equation

    Y^2 = F_a(x),    F_a(x) = p_a(x)^2 − 4 x^D,    Y = 2y+p_a(x).

For generic a, F_a is a squarefree degree-2D polynomial, as will also follow from the explicit branch analysis below. The curve in the algebraic torus is then smooth, and its toric compactification is a smooth genus-D−1 curve transverse to the four divisors. Its hyperelliptic model is the smooth projective model of this equation. In particular the integral comparison for a nondegenerate Laurent curve with polygon N_D applies. We use the notation J_a for its spectral Jacobian.

## 2. A full symmetric Galois group while the boundary remains fixed

Work first over Q(a), with a indeterminate. Since D is odd, the roots of F_a(x) are in bijection with the roots of

    G_a(t) = t^(2D) − 2 t^D + a t^2 + c_0.

The map is t↦x=t². Every root of G gives p_a(x)=2t^D so F_a(x)=0. Conversely F_a(x)=0 has x nonzero because c_0≠0. Its unique corresponding t is

    t = p_a(x)/(2 x^((D−1)/2)).

This satisfies t²=x as well as t^D=p_a(x)/2. Thus the two root sets and splitting fields coincide under mutually rational formulas over Q(a).

Consider the rational map of degree 2D on the projective t-line

    h(t) = (t^(2D) − 2 t^D + c_0)/t².

Its finite inverse-value equation h(t)=−a is precisely G_a(t)=0. It has poles at t=0 and infinity, of orders 2 and 2D−2. All finite critical points away from the poles are exactly the solutions of

    (D−1) A² − (D−2) A − c_0 = 0,     A=t^D,

because t³ h'(t) is twice the displayed polynomial. Let A_+>0 and A_-<0 be the two roots. They are nonzero and distinct. Each gives D distinct t values, each simple as a zero of h', since the quadratic has simple roots and d(t^D)/dt is nonzero at t≠0. Thus all 2D finite critical points are simple.

At any such point the critical value is

    h(t) = [A² − 2A + c_0]/t²
         = D A(A−1)/t²,                (1)

using c_0=(D−1)A²−(D−2)A. Within either A-group these values are distinct: t ranges over the Dth roots of that A, and because D is odd their squares are distinct. The common numerator is nonzero, since neither A=0 nor A=1 solves the quadratic (for A=1 it evaluates 1−c_0>0).

The magnitudes of the two groups are also different with our explicit choice c_0. Write a0=(D−2)/(D−1) and delta=−A_->0. Vieta gives A_+=a0+delta and delta(a0+delta)=c_0/(D−1). In particular

    0<delta <= c_0/(D−2) <= c_0 < 1,
    1/2 <= A_+ <= 1 − 1/[2(D−1)].

The upper bound follows since delta <= c_0 < 1/[2(D−1)], and the lower bound from a0>=1/2. By (1) the positive-group magnitude is

    R_+ = D A_+^(1−2/D) (1−A_+)
         >= D/(4(D−1)) > 1/4,

because A_+^(1−2/D)>=A_+>=1/2. The negative-group magnitude satisfies

    R_- = D delta^(1−2/D) (1+delta)
         <= 2D delta^(1/3)
         <= 2D c_0^(1/3) = 1/50.

Hence all 2D finite critical values are distinct. Each finite branch value of h has exactly one ramification point of index two; no other finite critical points exist. Its two poles both lie over infinity.

Remove all finite branch values and infinity from the target sphere, and all their preimages from the source sphere. The result is a connected unramified covering of degree 2D, because a sphere minus finitely many points is connected. Its monodromy group is transitive. The loops about finite branch values act by transpositions, and they generate the monodromy group since the loop about infinity is their inverse ordered product. A transitive group generated by transpositions is the full symmetric group: form the graph whose edges are the swapped pairs; the group acts transitively only if this graph is connected, and the edge transpositions of a connected graph generate every transposition by composition along paths. Thus the geometric Galois group of G_a over C(a) is S_(2D). It follows also that the Galois group over Q(a) is S_(2D), since the subgroup after extension of constants is already the full possible group. The root bijection proves the same symmetric group for F_a. In particular both polynomials are separable of degree 2D at the generic point.

This argument uses only elementary rational-map branch geometry; it does not infer Galois group from random specializations, numerical roots or presumed genericity.

## 3. Endomorphism ring of every transcendental-parameter Jacobian

Invoke the established theorem of Yuri G. Zarhin, *Hyperelliptic Jacobians without complex multiplication*, Mathematical Research Letters 7 (2000), 123–132, Theorem 2.1 and Remark 2.3 ([published author paper](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0001/MRL-2000-0007-0001-a011.pdf), [arXiv:math/9909052](https://arxiv.org/abs/math/9909052)). Its characteristic-zero conclusion is that if a separable irreducible polynomial of degree n>=5 has Galois group S_n or A_n, then the Jacobian of the smooth projective curve Y²=f(x) has geometric endomorphism ring Z. Here n=2D>=6, and the Galois group was proved in §2.

For complex a_0 transcendental over Q the field isomorphism Q(a)→Q(a_0) given by substitution sends F_a to F_(a_0), so the same result applies over an algebraic closure of Q(a_0). Base-changing that algebraically closed field to C does not alter the endomorphism ring (the standard homomorphism rigidity of abelian varieties under algebraically closed extensions). One description of the latter is that a homomorphism over a larger algebraically closed field spreads to a family of homomorphisms over a nonempty open part of an integral finite-type base over the smaller algebraically closed field. Specialize at a rational point and use the rigidity lemma for abelian varieties to conclude that the homomorphism agrees with this specialization; hence all homomorphisms descend. Consequently

    End_C(J_(a_0)) = Z.

All transcendental complex a are outside the finite set of branch-exception values (which are algebraic over Q), so this gives the stated generic assertion without needing an unproved assumption about very general toric curve monodromy. This family holds all boundary data fixed.

## 4. Compact mirror period torus versus spectral Jacobian

Use K081's integral comparison theorem: with Lambda=H_1(bar C,Z) and M the winding-zero compact mirror three-cycle lattice after quotient by its intersection radical and projection to Lambda,

    Lambda/M ≅ Z/D.

The interior-coefficient variations of mirror three-form periods (after the common constant factor 2pi i) are exactly the holomorphic differentials of the spectral curve. The corresponding compact-charge period torus is therefore

    A_a = H^0(bar C,Omega^1)^* / M,

where the period embedding of M is the restriction of that of Lambda; divide both lattices by the same normalization constant if desired. Inclusion M⊂Lambda gives an isogeny A_a→J_a with cyclic kernel Lambda/M of order D. The restriction of the principal polarization is positive, so A_a is an abelian variety as well as a compact complex torus.

Suppose A_a were isomorphic to J_a as an unpolarized complex torus. Translate the isomorphism to preserve origins, making it a group isomorphism (a holomorphic map between compact complex tori preserving origins is linear: lift it to their universal covers, whose derivative is lattice-periodic and therefore constant). Precomposing the cyclic isogeny by the inverse group isomorphism produces an endomorphism of J_a with finite cyclic kernel of order D>1. But End_C J_a=Z, so this endomorphism is multiplication by a nonzero integer m; its kernel is trivial if |m|=1 and is (Z/|m|)^(2g), not cyclic, if |m|>1. Contradiction. Alternatively its degree |m|^(2g) cannot be D since D<2^(2(D−1)) for D>=3.

This also excludes a birational equivalence between the compact abelian fibers: a rational map from a smooth abelian variety to an abelian variety extends to a morphism (abelian varieties contain no rational curves, and resolution of indeterminacy followed by descent gives the extension); if two abelian varieties are birational the two extended inverse maps are mutually inverse, hence an isomorphism. This is a fiberwise statement at the same curve and boundary data, not a claim about arbitrary identifications of the Hamiltonian base.

## Scope and existing ingredients

The original K081 obtains the integral index comparison for every polygon and its quantum obstruction. It gives a classical unpolarized nonisomorphism for a genus-one diamond family. The present statement adds higher genera, with genuinely fixed boundary coefficients and only one interior coefficient varied. The arithmetic argument that the full spectral Jacobian has End=Z is independent; it uses Zarhin's established theorem, with the relevant Galois hypothesis verified explicitly for this new family.

No claim that the full IIB physical theory uses M rather than an enriched charge lattice, and no full end-to-end Lean verification. In the compact-period convention, even ignoring polarization cannot fix the mismatch in these families.
