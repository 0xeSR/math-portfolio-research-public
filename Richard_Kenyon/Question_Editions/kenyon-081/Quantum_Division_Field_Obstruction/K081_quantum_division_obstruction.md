# K081 — all-genus birational quantum obstruction at generic parameters and roots of unity

## Exact scope

This supplements the integral comparison theorem of K081 for a nondegenerate Newton polygon of genus g>0. Use the notation there: the capped spectral curve lattice `Λ=H_1(bar C,Z)` has unimodular symplectic intersection matrix B_Λ. The reduced compact mirror-three-cycle lattice is M⊂Λ, of cyclic index D (the index of primitive boundary normals), with alternating elementary divisors 1,…,1,D. The reduced dimer **face** lattice has the same form as M; the reduced **full dimer** character lattice has the unimodular form as Λ. This note takes that already established integral comparison as input.

Goncharov–Kenyon, *Dimers and cluster integrable systems*, arXiv:1107.5588, §1.6 asks whether an integrable system via the toric Calabi–Yau and type-IIB construction agrees with the dimer one, including quantum structure. The prior K081 obstruction distinguished the full versus compact-period torus concretely in genus one by Laurent-algebra commutators. We strengthen it to **their abstract skew fraction fields at generic parameter in every genus**, even excluding a base-linear embedding in the problematic direction, not merely a monomial or seed-preserving equivalence. We also give central division degrees at roots of unity and show precisely the finite division extension supplied by the index-D inclusion.

We do not identify arbitrary type-IIB line operators or physical compactification sectors. The theorem is an obstruction to identifying the specified full dimer quantum field with the specified compact-period/face quantum field at the same quantum parameter.

## 1. Generic quantum tori and leading monomials in their fraction fields

Let K=C(q), q transcendental. For a free abelian lattice L of rank n with integer alternating form B, define the algebra

    R_L = ⊕_(a∈L) K X_a,
    X_a X_b = q^{B(a,b)} X_(a+b).

It is a domain (alternatively an iterated skew Laurent polynomial algebra), and it is left and right Ore: successive skew Laurent extensions by automorphisms preserve the noetherian domain property, and every noetherian domain has its classical Ore division ring. Write F_L for the Ore fraction division ring.

Choose a translation-invariant lexicographic order on L via any integer basis. For p≠0 in R_L write LT(p)=c X_a for its least monomial with its nonzero coefficient. The least exponent of pq is the sum of the least exponents: all other exponent pairs have strictly larger sum, by compatibility of the total order with addition. There is no cancellation of this unique least contribution. Hence LT(pq)=LT(p)LT(q).

The nonzero scalar monomials form a group because X_a^{-1}=X_(-a). The multiplicative map LT extends to F_L^× by

    LT(p s^{-1}) = LT(p) LT(s)^{-1}.

For explicit independence of fraction representation, if p s^{-1}=r t^{-1}, choose a right common denominator s u=t v using Ore. Then p u=r v, and the multiplicative equality on numerator and denominator gives LT(p)LT(s)^{-1}=LT(r)LT(t)^{-1}. The same common-denominator calculation for products proves that the extension is a group homomorphism. It fixes scalar monomials in K^×.

In particular, whenever nonzero U,V∈F_L satisfy

    U V = q^{2k} V U,

taking LT shows their least exponents a,b satisfy

    B(a,b)=k,

because the scalar monomial commutator is q^{2B(a,b)}, and q is transcendental. This reasoning places no assumption of monomiality or polynomiality on U and V.

## 2. No generic embedding of the full quantum phase field into the reduced compact-period field if D>1

Suppose F_Λ admits a K-linear algebra embedding into F_M. Choose integral bases e₁,…,e_(2g) of Λ and f₁,…,f_(2g) of M. Put U_i equal to the image of X_(e_i) under this arbitrary embedding, and let a_i∈Z^(2g) be the exponent coordinates of LT(U_i) in the M basis. Because the embedding fixes q,

    U_i U_j = q^{2 (B_Λ)_(ij)} U_j U_i.

By the preceding least-term lemma this implies the integer matrix identity

    B_Λ = Aᵀ B_M A,

where A is the integer matrix whose ith column is a_i. Taking determinants,

    1 = det(B_Λ) = (det A)² det(B_M) = (det A)² D².

For D>1 this is impossible for integer det A. Therefore **no such field embedding exists**, and in particular there is no K-linear field isomorphism/birational equivalence after an arbitrary change of quantum coordinates. The same proof works with q replaced by q^(−1) (overall orientation reversal). It is not intended to permit arbitrary changes of quantum parameter such as q↦q^D.

This works for all g, even when g≥2 and the two groups of scalar commutators alone coincide because both forms have a unit elementary divisor.

## 3. Exact index of the finite extension in the other direction

Use the actual integral inclusion M⊂Λ of index D. The torus and field inclusions give R_M⊂R_Λ and F_M⊂F_Λ because the intersection form is literally restricted. Choose a transversal t₁,…,t_D of Λ/M. Monomials X_(t_i) normalize R_M by scalar commutations, and therefore normalize its fraction division ring F_M.

Inside F_Λ, put

    E = ⊕_(i=1)^D X_(t_i) F_M.

The expression is indeed direct: clear a common right denominator in F_M by Ore; the resulting finite sum over distinct exponent cosets in R_Λ vanishes only if all numerators are zero. Products remain in E because X_(t_i) normalize F_M and every exponent sum t_i+t_j lies in exactly one transversal coset. Thus E is a finite-dimensional right F_M vector space and a subring of a division ring. For any nonzero s∈E, left multiplication by s is injective and right F_M-linear, hence surjective by finite-dimensional linear algebra over a division ring. In particular s has a right inverse in E, which is its actual inverse in F_Λ. So E is a division subring containing every monomial in Λ, and therefore the entire Ore fraction division ring F_Λ. Consequently

    [F_Λ:F_M]_right = D,

and the corresponding left dimension is also D (by the same common-denominator argument on left). In particular the natural index-D restriction loses genuine noncommuting algebraic information; it is an exact proper finite extension when D>1. Together with §2 it excludes even an abstract reverse base-linear embedding.

## 4. Root-of-unity obstruction via exact central division degrees

Specialize q to a nonzero complex root of unity and let ℓ denote the multiplicative order of q². For a nondegenerate alternating lattice L of rank 2g, define

    L_ℓ = {a∈L : B(a,b)≡0 mod ℓ for all b∈L}.

A finite sum commutes with all basis monomials iff each exponent lies in L_ℓ, because conjugating by a monomial multiplies each summand by its scalar commutator and preserves distinct exponents. Thus the center of R_L is the twisted group algebra on L_ℓ (commutative and an integral domain). Write K_c for its fraction field. Central localization R_L⊗_Z K_c, where Z is this center, has a basis of scalar monomials indexed by the finite coset group L/L_ℓ and hence dimension [L:L_ℓ]; distinct coset monomials are independent by clearing denominators. It remains a domain. It is a finite-dimensional K_c-algebra, so every nonzero element is invertible by injectivity/surjectivity of multiplication, making it precisely the Ore fraction division ring. Its center is K_c: expand in this coset basis and again test commuting with each basis monomial, which forces the trivial coset only.

If the elementary divisors of B are d₁,…,d_g>0, a symplectic Smith basis puts B into blocks d_i J. In each block the condition ℓ|d_i a₁ and ℓ|d_i a₂ says both coordinates are divisible by ℓ/gcd(ℓ,d_i). Hence

    [L:L_ℓ] = ∏_(i=1)^g ( ℓ/gcd(ℓ,d_i) )².

This is the squared central division degree (equivalently the squared PI degree of the torus). The unimodular full dimer reduced field has degree ℓ^g. The reduced compact-period/face field has degree

    ℓ^g / gcd(ℓ,D).

Whenever gcd(ℓ,D)>1, these degrees are distinct. The fields cannot be isomorphic even without specifying how the respective centers are identified, since any isomorphism sends center to center and preserves dimension over it. This also rules out quantum birational equivalence after this specialization. We do not claim the two fields become isomorphic whenever gcd=1.

## Example families, and scope

For every D≥2 choose the parallelogram with edge vectors (0,1) and (D,−1), both primitive, and vertices 0,v,w,v+w. Up to the fixed dual lattice quarter-turn, the primitive normals generate a rank-two lattice of index D. Euclidean area D and boundary lattice count 4 give genus g=D−1 by Pick's theorem. Thus index mismatch appears in arbitrarily high genus, not only the diamond. At generic q the obstruction applies to every such polygon. At roots of unity choose ℓ a prime dividing D to see the PI-degree mismatch.

The previous integral comparison gives the reduced face and compact-period lattices the same alternating form, so no discrepancy is asserted between those two (a basis identification presents their quantum tori). The obstruction is exactly the difference between the **full** dimer phase field and the compact-period/face field at fixed quantum parameter; an enrichment of the IIB construction by extra charge sectors could alter the physical lattice and is outside the theorem. No independent claim about topological-string quantization conditions is made. The source asks about all physical sectors as well, so this is a stronger exact partial response rather than a blanket theorem about IIB compactification.

Independent AI-assisted written mathematical proof, using the prior K081 integral lattice theorem as input; not end-to-end Lean.
