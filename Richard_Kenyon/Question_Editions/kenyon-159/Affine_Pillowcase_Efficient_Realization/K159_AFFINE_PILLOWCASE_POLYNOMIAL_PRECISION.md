# K159: efficient explicit realization of affine pillowcase maps

## Scope and theorem

The primary question is Cannon–Floyd–Kenyon–Parry, *Constructing rational maps from subdivision rules*, Question 5.1, p. 24 ([source](https://personal.math.vt.edu/wfloyd/research/papers/ratsub.pdf#page=24)): an efficient explicit rational realization procedure for critically finite branched maps. Established decidability and general construction are not a polynomial complexity result. This note establishes a polynomial bit-complexity numerical realization for a restricted, explicit input class, namely affine pillowcase maps. It uses classical elliptic-function/Vélu isogeny formulas, not a novelty claim for those identities or for recognition of Lattès maps. No claim is made that it solves arbitrary K159 or even extracts an affine pillowcase presentation efficiently from an arbitrary subdivided sphere.

**Theorem.** Input: a 2-by-2 integer matrix A with D=det A≥2 and a half-integral vector b modulo Z². The topological branched map of (R²/Z²)/(±1) induced by v↦Av+b has a rational realization in this fixed affine marking if A is scalar, or if (tr A)²<4D. For those inputs there is an explicit deterministic algorithm returning all complex numerator and denominator coefficients of a fixed degree-D rational representative to absolute error ≤2^(-p) per coefficient, in bit time polynomial in D, p, and the binary bit length L of the input entries. The exact representative is given by finite formulas in rapidly convergent series, and the approximations have rigorous error bounds. Non-scalar matrices with real eigenvalues cannot be realized by a holomorphic endomorphism of a complex torus with this marked homology action. This is the standard affine torus criterion, not an additional assertion here about an unmarked or more general topological input.

The dependence on D is appropriate to explicit degree-D coefficient output. It is not polynomial in log D when D itself is binary encoded. All marked point correspondence is inherited from explicit affine coordinates, not merely matched by branch portrait.

## 1. Construct the marked complex torus

Write A=[[a,cross],[c,a2]] with columns giving images of the two input lattice basis vectors. In the non-scalar case with discriminant negative, c≠0. Choose the unique upper-half-plane solution τ of

    c τ² +(a-a2) τ - cross = 0,

and set α=a+cτ. Then ατ=cross+a2 τ, so the real orientation-preserving map (u,v)↦u+vτ conjugates A to complex multiplication by α on C/Λ, Λ=Z+Zτ. Consequently |α|²=D. In the scalar case choose τ=i and α=a.

Change the integer lattice basis by an orientation-preserving unimodular matrix U to obtain |Re τ|≤1/2 and |τ|≥1, and rescale its first complex basis vector to one. Replace A,b by U^-1 A U,U^-1 b. This preserves the original marking through the explicit coordinate map. In the non-scalar case this is ordinary binary positive-definite quadratic-form reduction: the initial form is Q(m,n)=|c| |m+nτ|² up to a positive scalar chosen to clear denominators (equivalently use c² times the modulus square, which has integral coefficients since τ+barτ=(a2-a)/c and τ barτ= -cross/c). Its coefficients have O(L) bits. Use nearest-integer shears to reduce the cross coefficient of Q=A0 m²+2B0 mn+C0 n² to |2B0|≤A0, and swap axes with one sign reversal whenever C0<A0. This is logarithmically many swaps: if a swap leaves new leading coefficient C0>A0/2, the next nearest shear has magnitude at most one and the resulting trailing coefficient is either A0 or A0-2|B0|+C0≥C0, so reduction stops. Otherwise the leading positive integer at least halves. Each exact integer shear has polynomial bit length, the form coefficients do not grow beyond simple polynomial bounds in the initial coefficients during reduction, and the product U of O(L) shear/swap matrices has O(L²) bits, which suffices here. Thus reduction takes poly(L) bit operations. The reduced formula has Im τ≥√3/2 and Im τ=√(4D-(tr A)²)/(2|c|)≤√D. In scalar case Im τ=1. The translation β=b1+b2τ is a half-period; shifting b by integers is immaterial.

The quotient by sign is canonically represented by x=wp_Λ(z), with z a complex torus coordinate. Since 2β∈Λ, the affine torus endomorphism z↦αz+β descends to the rational map R specified by

    R(wp_Λ(z)) = wp_Λ(αz+β).

The quotient homeomorphism induced by u+vτ retains all prescribed labels. Every critical value belongs to the image of the 2-torsion set: the upstairs torus map is unramified, and downstairs ramification occurs only over a branch point of the sign quotient. The affine torus map preserves 2-torsion because β is a half-period. Thus the resulting map is critically finite. This proves topological realization, before any numerical approximations.

For the stated criterion's converse at the torus level: a complex-linear self-map of a one-dimensional complex torus acts on real homology by a real 2-by-2 matrix similar to multiplication by α. If α is real that matrix is scalar; if not, its eigenvalues are complex conjugates and its discriminant is negative.

## 2. Exact rational formula without solving high-degree equations

Enumerate the finite group K=α^-1 Λ/Λ of size D. In real coordinates it is A^-1 Z²/Z². Since adj(A) has integer entries, every element has a representative (r/D,s/D) in (-1/2,1/2]². A simple polynomial enumeration loops over D² residues, keeps those with A(r,s)^T=0 mod D, and identifies pairs of opposite residues. (More efficient Smith normal form enumeration is optional.)

For a nonzero representative w, put u=wp_Λ(w). The distinct ±-orbits have distinct u because wp gives the degree-two sign quotient. Write the invariants as g2,g3, so wp'(z)²=4wp(z)³-g2 wp(z)-g3. A kernel orbit has size one precisely when 2w∈Λ.

For the zero-translation map R0 define

    H_u(x) = (3u²-g2/4)/(x-u)                                if 2w∈Λ,
    H_u(x) = (4u³-g2u-g3)/(x-u)²+(6u²-g2/2)/(x-u)             otherwise.

Then the exact formula is

    R0(x) = α^(-2) [ x + Σ_{nonzero ±-orbits of K} H_u(x) ].

Proof: the lattice Λ'=α^-1Λ is the union of the cosets of Λ indexed by K. The defining normally convergent series for wp, regrouped over these finitely many cosets, gives

    α² wp_Λ(αz)=wp_Λ'(z)=wp_Λ(z)+Σ_{w∈K\{0}}(wp_Λ(z+w)-wp_Λ(w)).

Here wp_Λ' is notation for the Weierstrass function of the enlarged lattice Λ', not a derivative. For singleton w, the usual Weierstrass addition formula gives wp(z+w)-u=(3u²-g2/4)/(x-u), using wp'(w)=0. For a pair ±w, apply that addition formula twice; the mixed derivative terms cancel. Substitution of the cubic identity and expansion at x=u yields precisely the stated H_u. All formulas extend across poles as meromorphic identities. These are classical isogeny identities; compare DLMF §§23.2,23.10 and Vélu, *Isogénies entre courbes elliptiques*, C.R. Acad. Sci. Paris (1971).

Let m_u=1 or 2 be the orbit size and Q(x)=∏(x-u)^(m_u), monic degree D-1. Construct P(x)=α^(-2)(xQ+Σ H_u Q) by multiplying factors and forming each quotient by omitting those known factors, never numerical polynomial division or division by u-u'. The leading coefficient of P is α^(-2), nonzero. For an orbit of size two its highest pole coefficient is wp'(w)²≠0; for a singleton it is 3u²-g2/4=(u-e')(u-e'')≠0 with the other two half-period values e',e'' distinct. Consequently P and Q have no common factor, and R0=P/Q has exact degree D.

For β=0 use P,Q as output. Otherwise let e=wp(β), a root of the cubic. Translation by β on the sign quotient acts by x↦e+(3e²-g2/4)/(x-e). Therefore output the numerator-denominator pair

    ( e(P-eQ)+(3e²-g2/4)Q , P-eQ ).

This is a Möbius postcomposition of R0 by a nonsingular transformation; the pair again has no common root and exact degree D. The displayed normalization is fixed throughout the algorithm; coefficient errors therefore have an unambiguous absolute meaning.

## 3. Polynomial-time rigorous evaluation of all needed constants

We need wp at D-1 or fewer nontrivial torsion representatives, plus the three nontrivial two-torsion representatives. Choose (-1/2,1/2] coordinates for each. The half-period values e1,e2,e3 also give

    g2=-4(e1e2+e1e3+e2e3),   g3=4 e1e2e3.

No slow double-lattice truncation is needed. The classical partial fraction sum over horizontal integer rows gives

    wp_Λ(z)=π² csc²(πz)-π²/3
             +π² Σ_{n∈Z\{0}} [csc²(π(z-nτ))-csc²(πnτ)].

This follows from the normally convergent defining difference series and Σ_{m∈Z}(w-m)^(-2)=π² csc²(πw), with the n=0 omitted-term subtraction Σ_{m≠0}m^(-2)=π²/3. See [DLMF 23.2](https://dlmf.nist.gov/23.2) and [23.8](https://dlmf.nist.gov/23.8).

For z=r+sτ with |r|,|s|≤1/2, nontrivial torsion denominators at most max(D,2)=D, we have |Im(z-nτ)|≥(|n|-1/2)√3/2 for n≠0. Since |sin(π(x+iy))|²=sin²(πx)+sinh²(πy), all these nonzero rows and subtracted terms have uniformly geometrically decaying absolute values. For example sinh v≥(1-e^(-π√3/2))e^v/2 for v≥π√3/4, so summands are bounded by C exp(-π√3(|n|-1/2)) with an explicit absolute C. Thus truncating to |n|≤N=O(t+1) gives error ≤2^(-t-3) uniformly in the reduced lattice and all torsion labels.

For the zero row, if s≠0 then |Im z|≥√3/(2D), whereas if s=0 then the nonzero rational r has distance ≥1/D from any integer. The same sine identity, with sinh v≥v and sin πr≥2|r| for |r|≤1/2, gives |sin πz|≥c0/D for an absolute explicit positive c0. Consequently all wp samples have magnitude O(D²), uniformly; the half-period samples are bounded by an absolute constant by the identical argument with denominator 2, hence g2,g3 are uniformly bounded.

All elementary evaluations can be carried out with certified rational intervals: τ follows by exact integer discriminant and square-root bisection, and π, exponentials, sin and cos by convergent Taylor/argument-reduction computations. To avoid large endpoint exponentials, evaluate csc²(πw) in the upper half-plane as -4 exp(2πiw)/(1-exp(2πiw))² (for lower half-plane use evenness); the exponentially small numerator never requires exponentially many integer bits. When Im w=0 and w not integer, the denominator's magnitude is exactly 2|sin πw|≥c/D. In upper half-plane, |1-exp(2πiw)|=2 exp(-π Im w)|sin πw|, and for 0≤Im w≤1 this is bounded below by c'/D at the zero row and constant on the nonzero rows; for Im w>1 it is at least 1-exp(-2π). Intermediate precision t+O(log D+log(N+1)) therefore suffices for evaluating each summand to error ≤2^(-t-3)/(2N+1), allowing the size O(N√D) bound on the unscaled imaginary argument. Complex exponential at such argument with nonpositive real part is polynomial-time approximate: if needed its argument below a negative threshold can be set to zero with a certified tail bound, otherwise standard Taylor series with O(poly(t+log D+log N)) operations after scaling and squaring suffices. The real phase is reduced modulo 2π; the real part of z-nτ is O(N) because |Re τ|≤1/2. Alternatively direct evaluation on unreduced polynomial-size arguments still gives a polynomial bound in D and t. Interval denominator inversion is valid by the displayed lower bound. Combining evaluations with the geometric truncation gives absolute t-bit precision for every constant in bit time polynomial in D,L,t. α can be evaluated to the same precision in poly(L,t) via τ and the exact integer trace/discriminant, since |α|=√D. Working with the expression α=(tr A + i ε√(4D-(tr A)²))/2 (the sign ε is determined by c) avoids a large subtraction.

## 4. Coefficient error and final bit complexity

All base constants supplied to the coefficient arithmetic have magnitude ≤C(D+1)^q for absolute C,q; in particular |α^-2|=1/D. Treat α^-2 as an independently evaluated base constant. Each coefficient of Q, of omitted-factor products, and of P is a sum of products of O(D) base constants, integer coefficients of absolute size at most 2^O(D), and O(D) terms from the displayed H_u. More explicitly take 1-norm of coefficient vectors: each linear factor has norm ≤1+C D²; its exponent is at most 2 and the total number of factors counted with multiplicity is D-1. All omitted-factor products have norm ≤(1+C D²)^D. Their sensitivity to perturbations in the constants follows by telescoping products, hence ≤D(2+C D²)^(D-1) times the maximum base error. The scalar coefficients in H_u are cubic polynomials in base constants, with polynomial magnitude and derivative. There are at most D terms, and the translation composition uses only a constant number of extra products and sums. Therefore a universal effectively computable constant c1 exists such that the absolute error in all final coefficients is at most 2^(c1 D log2(D+2)) times the maximum base error, if the latter is ≤1. Take t=p+ceil(c1 D log2(D+2))+10.

One implementation evaluates dyadic approximations to those base constants and performs all subsequent polynomial multiplication and scalar arithmetic exactly as rational dyadic arithmetic. Denominators then have O(D t) bits and magnitudes O(D log(D+2)) bits; numerator bit size is correspondingly polynomial. Using schoolbook products, forming the O(D) omitted-factor products separately still takes polynomially many operations (O(D^3) elementary coefficient products suffices). No cancellation-sensitive divisions or roots of high-degree polynomials occur. Coupled with the polynomial constant-evaluation complexity, this proves the theorem. Rounding output coefficients to a finer dyadic grid consumes at most an additional 2^(-p-2) each, absorbed in the guard bits.

The algorithm is thus a concrete explicit, certifiable polynomial-precision construction for the affine pillowcase class in its natural presentation, including both scalar and non-real-spectrum cases. Dense exact algebraic coefficient output, polynomial extraction of A,b from arbitrary cellular data, all hyperbolic orbifold cases, and arbitrary K159 remain outside scope.

## References and novelty caution

The torus quotient and complex multiplication criterion are classical Lattès-map theory. The lattice coset formula and addition identity are closely related to Vélu's explicit isogeny formulas (1971), and the analytic expansions are standard. The contribution of this note is their combination into a rigorous degree/precision bit-complexity algorithm for explicitly affine marked pillowcase inputs, avoiding dense algebraic root-solving and any topological marking search. It is not asserted that this particular complexity observation is absent from all prior elliptic-function or isogeny algorithm literature, nor that this constitutes a new complete solution of the source question. For general prior algorithms see Bonnot–Braverman–Yampolsky ([arXiv:1009.5713](https://arxiv.org/abs/1009.5713)) and Bartholdi–Dudko ([arXiv:1512.05948](https://arxiv.org/abs/1512.05948)). No new Lean formalization is provided.
