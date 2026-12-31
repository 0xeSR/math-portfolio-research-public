# K081: generic quantum division-field obstruction even under arbitrary center/quantum-parameter automorphisms

**Theorem.** Let two nondegenerate integral alternating lattices of rank 2g>0 have respective forms B_1 unimodular and B_2 of elementary divisors 1,...,1,D with D>1. Write their generic quantum torus Ore fraction division rings over C(q) as F_1 and F_2, with multiplication X_a X_b = q^(B_i(a,b)) X_(a+b). Then F_1 and F_2 are not isomorphic even as abstract C-algebras, without requiring that an isomorphism preserve the chosen rational quantum parameter q. In particular any proposed rational reparametrization of q at the center fails.

For K081, the established toric comparison identifies B_1 with the full reduced dimer character lattice and B_2 with the reduced compact mirror period (or face) lattice. The prior quantum division-field obstruction already showed no C(q)-linear embedding of F_1 into F_2 or isomorphism. This supplement removes the fixed-parameter assumption for isomorphisms. It does not claim the same for arbitrary non-surjective maps changing the center, and does not settle the physical full-charge choice.

## 1. The intrinsic centers

Let L be one such lattice of rank n with nondegenerate form B, K=C(q), and X_i the quantum monomials for any integral basis e_i. Then the twisted Laurent algebra is an iterated skew Laurent polynomial algebra: X_i X_j = q^(2B(e_i,e_j)) X_j X_i and products of sorted basis powers correspond to the X_a up to nonzero K-scalars. In particular it is a domain with left/right Ore fraction field, as in the prior note.

Embed this algebra into a division ring of iterated skew Laurent series as follows. Begin with K and adjoin X_1 using ordinary Laurent series with integral exponents bounded below. For each further X_j adjoin formal skew Laurent series with coefficients in the preceding division ring and integer exponents in X_j bounded below, using the automorphism that scales each earlier X_i by q^(2B(e_j,e_i)) and fixes K. This automorphism extends recursively on all previous series by coefficientwise substitution: scalar scaling of a variable preserves its exponent support, and diagonal scalings respect the existing commutation factors. Multiplication of the skew Laurent series is well-defined since each coefficient in the newest variable's product is a finite sum (exponents of both factors are bounded below). Each nonzero series has an invertible leading term and the inverse of one plus a positive-exponent tail is the formal geometric series; thus the resulting series ring is a division ring at every step. The sorted monomials have distinct exponents, so the quantum torus algebra embeds faithfully, and its Ore fraction division ring embeds by the Ore universal property.

Every element in the iterated series has unique coefficients in K on the nested exponent expansion. Conjugation by any basis monomial X_i acts coefficientwise, multiplying the component of lattice exponent a by q^(2B(e_i,a)). This follows inductively through the nested series because it fixes K and scales each generator by its scalar commutator, preserving every exponent support. Therefore an element that commutes with every X_i can have a nonzero coefficient only at exponents a for which q^(2B(e_i,a))=1 for all i. Transcendence of q forces B(e_i,a)=0 for all i; nondegeneracy of B then forces a=0. Such an element is a scalar in K. Conversely every K-scalar commutes with everything.

Thus

    Z(F_L)=C(q)

for any of these nondegenerate lattices. This proof does not assume an isomorphism preserves monomial coordinates.

## 2. Leading terms restrict scalar commutators

For completeness, use the lexicographic total order on L, compatible with its addition. For a nonzero finite torus polynomial p define LT(p) as its least scalar monomial. The least exponent of any product is the sum of the least exponents, with exactly one contributing exponent pair, so LT(pq)=LT(p)LT(q). This map extends multiplicatively to F_L^× by LT(ps^(-1))=LT(p)LT(s)^(-1), well-defined by common right denominators in the Ore fraction field. It fixes every nonzero central scalar.

In particular, if any two nonzero elements U,V of F_L obey U V = c V U for a scalar c in C(q)^×, the equality of leading terms shows

    c = q^(2B(a,b)),

where a,b∈L are the exponent components of LT(U),LT(V). This is the scalar commutator conclusion of the prior note, expressed for an arbitrary rational scalar instead of presupposing it a monomial. It excludes no nonmonomial choice of U,V.

## 3. A center automorphism cannot absorb the index

Suppose a C-algebra isomorphism phi:F_1→F_2 existed. Its restriction to the intrinsic centers is an automorphism of C(q) fixing C. Thus phi(q)=f(q), where f is a rational function having a rational compositional inverse; the multiplicativity of degrees under composition shows f is a degree-one Möbius function.

In the unimodular alternating lattice B_1 choose two integral basis vectors e,f0 with B_1(e,f0)=1 (a symplectic Smith basis exists). Their scalar monomial commutator is q². Apply phi to their defining commutation equation; the images U,V in F_2 satisfy

    U V = f(q)^2 V U.

By §2 there is an integer k with f(q)^2=q^(2k). In the field C(q) this implies f(q)=q^k or f(q)=−q^k. Since f is nonconstant degree one, k must equal +1 or −1. Consequently the only possible behavior of the commutator parameter under such an isomorphism is

    phi(q^2)=q^2  or  phi(q^2)=q^(−2).

Choose any integral bases e_i of L_1, f_j of L_2 and let the least exponent vectors of phi(X_(e_i)) be the columns of an integer matrix A in the latter basis. Let sigma∈{+1,−1} be the sign just determined. Their full system of scalar commutation relations becomes by §2

    A^T B_2 A = sigma B_1.

Taking determinants (the rank 2g is even),

    (det A)^2 D² = det(sigma B_1) = 1,

impossible for integer A when D>1. This contradiction proves the theorem.

The restriction to isomorphisms is intentional: a non-surjective center-changing embedding could map C(q) into a proper subfield of the center or only into the centralizer of the image. Such a map need not have a degree-one center transformation. The earlier C(q)-linear embedding result remains valid, but this argument does not assert that every C-algebra embedding is impossible.

## Scope

The source Goncharov–Kenyon, arXiv:1107.5588 §1.6, asks for an identification including quantum integrability. The theorem strengthens the obstruction in the precise compact-period/full-dimer convention: not even an arbitrary C-linear division field equivalence can repair the mismatch by changing the quantum parameter rationally. It still does not exclude an enriched physical charge lattice that restores the unimodular full lattice, nor specialization at a root of unity (treated separately in the earlier note).

Written proof, not principal Lean verification.
