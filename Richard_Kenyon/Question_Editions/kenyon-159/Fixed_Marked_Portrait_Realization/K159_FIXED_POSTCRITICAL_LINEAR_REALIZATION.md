# K159: polynomial-time hyperbolic realizations with three postcritical points, and fixed-portrait candidate lists

**Theorem 1 (exact constructive output).** Given the marked combinatorial cellular description of a degree-d critically finite branched map that is promised rationally realizable, if its postcritical set P consists of exactly three points and every critical point belongs to P, then an exact rational realization with rational coefficients in fixed marked coordinates can be computed deterministically in bit time polynomial in the size of the explicit cellular input. The algorithm returns the rational realization of the original marking, not merely a map with the same local degrees. This includes arbitrarily high-degree hyperbolic-orbifold maps (e.g. three critically fixed points).

**Theorem 2 (branch-portrait list).** Fix m>=4. For a specified degree-d critically finite portrait on m ordered marked points that are exactly the postcritical set P and contain the entire critical set (the portrait gives the image of each marked point and its exact local degree, with sum of ramification deficits 2d−2), one can list all normalized rational realizations of the portrait in time polynomial in d and the binary length of the portrait, with exponent depending on fixed m. More precisely the output consists of algebraic sample representations of the coefficients and marked coordinates, with polynomial degree and bit size; coefficient approximations to p bits are also polynomial in p and d. The list is a list of branching-data realizations, not an effective selection of a particular topological marking among them.

These results are additional scoped positive constructions beyond earlier parabolic-orbifold algorithms. Source Cannon–Floyd–Kenyon–Parry, *Constructing rational maps from subdivision rules*, §5 Question 5.1 p.24 ([original PDF](https://personal.math.vt.edu/wfloyd/research/papers/ratsub.pdf#page=24)) asks efficient explicit construction of a rational realization of a given critically finite branched map, and comments on constructing a rational map with specific branching data. They explicitly note an affirmative answer already known for quadratic polynomials and other special classes. The present fixed-point-count linear mechanism is elementary and does not claim priority over existing critically fixed formulas or exact low-complexity portrait algorithms.

## 1. Homogeneous linear interpolation

Fix an ordered configuration of the m marked points x_i on the Riemann sphere, normalized by x_1=0,x_2=1,x_3=infinity. Assign an index s(i) with required image x_(s(i)), and integer local degree e_i>=1. Every critical point is among the marked points, so the required ramification deficits satisfy

    sum_i (e_i−1)=2d−2,     sum_i e_i=2d−2+m.        (1)

Use homogeneous binary forms F(X,Y),G(X,Y) of degree d, with 2d+2 unknown coefficients. The rational map represented by [F:G] takes x_i to x_(s(i))=[u_i:v_i] and has local degree at least e_i at x_i precisely if

    v_i F(X,Y) − u_i G(X,Y)

vanishes to order at least e_i there, assuming the pair is coprime (so the image is defined). This is a homogeneous linear system in F,G: at finite x_i demand vanishing of the e_i Taylor coefficients in X−x_i after setting Y=1; at infinity set X=1 and demand vanishing of the e_i initial Taylor coefficients in Y. These linear conditions remain meaningful for arbitrary pairs (including degenerate pairs) before testing coprimality. The input from a cellular branched covering supplies the local e_i by counting sectors and the image labels by the vertex map; this is finite combinatorial extraction, polynomial in explicit incidence size.

Suppose a genuinely valid coprime degree-d solution (F,G) exists. For every other linear-system solution (F',G'), the homogeneous cross polynomial

    W = F G' − F' G

of degree 2d vanishes to order ≥e_i at x_i. To check this, work in either local affine chart at x_i. If v_i≠0, write v_iF=u_iG+h and v_iF'=u_iG'+h' with h,h' divisible by the corresponding local coordinate power; then v_iW=hG'−h'G has that divisibility. If v_i=0 use the analogous equations involving G,G'. Summing multiplicities at distinct points gives ≥2d−2+m>2d for m>=3, so W is identically zero. Unique factorization for homogeneous polynomials and coprimality of F,G imply (F',G') is a common scalar multiple of (F,G) (or both zero): F divides F' and G divides G' by the cross equality, and the given homogeneous degrees then force scalar multiples. In particular the matrix has kernel dimension exactly one and rank 2d+1 whenever there is a valid realization of this portrait at this marked configuration. We will use this fact without assuming arbitrary configurations have a solution.

Conversely any coprime pair from the linear kernel has precisely the local degrees e_i and no further critical points by the Riemann–Hurwitz equality (1). Higher multiplicity or an extra critical point would violate that equality. Thus the linear equations plus nonzero resultant are sufficient.

## 2. Three postcritical points: the marking is automatically right

For m=3 both the source points and target points are specified by the fixed coordinates 0,1,infinity. There are no unknown marked coordinates. The matrix of (1) has 2d+1 rows and 2d+2 columns, all integer entries of absolute value at most 2^d (from binomial Taylor coefficients at 1) or {-1,0,1} from 0 and infinity.

Under the realization promise, take any Thurston-equivalent rational map with the same marked points normalized to 0,1,infinity. Its coprime homogeneous pair belongs to the kernel. The uniqueness argument above proves that computing any nonzero rational kernel vector returns exactly the same map, without needing to distinguish candidates by their marking. Its coefficients are rational since the integer matrix has nullity one over C and its rational rank is the same. Compute such a vector by fraction-free Gaussian elimination, or by signed maximal minors. The determinants are of size O(d) and entry bit-length O(d), so Hadamard gives numerator and denominator bit-length O(d²+d log d). Standard exact elimination uses a polynomial number of integer arithmetic steps of polynomial bit-length. This is a polynomial bit-complexity exact realization in the explicit degree-d setting; the number of cells in a cellular description of a covering of a marked sphere is at least d.

If checking arbitrary inputs without the promise, one may also test the computed resultant and local equations. A positive portrait solution does not prove equivalence to the input marking without an independent equivalence test; Theorem 1 needs the realization promise.

For an explicit infinite hyperbolic family, take

    f_m(z) = z^(m+1) P_m(z)/Q_m(z)

with degree d=2m+1, and require all three marked points fixed with local degrees as follows: e_0=e_infinity=m+1, e_1=2m+1. Their sum equals 4m+3=2d+1. The interpolation kernel has coprime solution
    f(z)= [1+(z−1)^d /Q(z)] in affine notation,
where Q(z) = − sum_(k=0)^m binom(d,k) (-1)^(d−k) z^k,
and F(z)=Q(z)+(z−1)^d.
Indeed F has exact zero order m+1 at 0, Q has nonzero constant, and Q has degree m, so local degree at infinity is d−m=m+1. Also F−Q=(z−1)^d. The two polynomials could share a root only at z=1, but Q(1)≠0 by the alternating partial binomial identity sum_(k=0)^m (−1)^k binom(d,k)=(−1)^m binom(d−1,m). Thus f is a well-defined degree-d rational map, local degree d at 1, local degree m+1 at 0 and infinity, with all three fixed. For m>=1 all three are critical and their ramification accounts for 2d−2, so there are no others. The orbifold has all three weights infinity (each marked point itself a periodic critical point), negative Euler characteristic, and is hyperbolic. This verifies the class is not a reformulation of the previous parabolic cases.

## 3. Fixed m>=4: eliminate all coefficient unknowns before algebraic sampling

Normalize x_1=0,x_2=1,x_3=infinity and let t=(t_4,...,t_m) denote the remaining distinct finite complex marked coordinates, avoiding 0 and 1. In every matrix entry of §1, substitute [u_i:v_i]=[x_(s(i)):1] when the image is finite and [1:0] at infinity. Entries of the resulting r-by-n matrix A(t), r=2d−2+m, n=2d+2, are multivariate polynomials of degree at most d+1 and integer coefficient bit-length O(d).

For every subset I of n−1 rows, let C_I(t) be the n-component signed cofactor vector of that (n−1)-by-n row submatrix. Its jth component is a signed determinant of its submatrix deleting column j. By Laplace expansion C_I is in the kernel of the selected submatrix. At any t where the full matrix has rank n−1, some such vector is nonzero and spans the kernel. Here

    #choices I = binom(2d−2+m,2d+1)
               = binom(2d−2+m,m−3),

which is polynomial in d for fixed m. Every component of each C_I has degree O(d²) in the fixed m−3 complex variables. Its coefficient bit-length is polynomial in d: determinants are sums of O(d)! products of O(d) entries, each polynomial in fixed dimension and degree O(d), so the number of contributing terms to each coefficient is bounded by factorial times polynomial(d)^O(d), and product coefficient bits are polynomial. Determinants can be computed directly by interpolation on enough integer grids and exact arithmetic, of polynomial size in d for fixed m−3 and polynomial bit complexity, or by standard exact polynomial elimination.

For each I, encode the remaining construction in t alone:
- the marked coordinates are distinct and avoid 0,1;
- C_I(t) is nonzero;
- A(t) C_I(t)=0;
- the nonzero resultant of the corresponding two degree-d homogeneous forms.

The last is polynomial in the cofactor entries, so has degree O(d³) and coefficient bit-length polynomial in d, computable by an ordinary Sylvester determinant with polynomial complexity in fixed dimension. The nonvanishing inequalities, after splitting into real and imaginary parts, are polynomial inequalities in only 2(m−3) real variables. By §1 these semialgebraic sets are exactly the t configurations yielding realizable normalized degree-d rational maps for the specified portrait. No coefficient variables remain.

A standard real-algebraic sampling algorithm in fixed dimension (e.g. Basu, *Algorithms in Real Algebraic Geometry: A Survey*, arXiv:1409.1534, Theorem 2.16, the algorithm obtaining samples meeting semialgebraically connected components) has arithmetic and bit complexity polynomial in the number of polynomials, their degrees and their coefficient bit-length for this fixed variable count. It produces algebraic representations of polynomial size; evaluating rational polynomial expressions C_I in fixed-dimensional algebraic sample data also costs polynomially many bit operations. A common normalization of the projective pair can be chosen by dividing by one nonzero coordinate. Standard algebraic-number root isolation and refinement have bit complexity polynomial in the representation size and p.

We must justify why the finite samples list *all* valid configurations, not just one representative of each positive-dimensional component. Any valid realization of this portrait with m>=4 and all critical points among P is hyperbolic-orbifold, because the only parabolic signature with at least four postcritical points is (2,2,2,2), with exactly four points, and a map with that orbifold must be locally unramified at each postcritical point: at such x the orbifold weight 2 at f(x) is divisible by e_x times the weight 2 at x. Thus e_x=1, contradicting that the entire critical set of a degree d≥2 map belongs to P. (The other parabolic signatures have at most three points; the portrait set here is precisely the whole postcritical set, checkable by taking forward orbits of the labeled critical points.) Any path of valid configurations and corresponding maps preserves the marked topological equivalence class: the labels move without collision and the local branch behavior is fixed, so use isotopy extension of the moving marked points and covering homotopy lifting over the punctured sphere, extending over branch points. After conjugating simultaneously to keep the marked points fixed, this yields Thurston equivalence by isotopic identifications. Equivalently use the connected-component lemma in the existing K159 manuscript.

The hyperbolic-orbifold rigidity theorem says such a class has a unique rational representative up to Möbius conjugacy. With the first three marked points fixed at 0,1,infinity, the conjugacy must be the identity when it respects the labels. Semialgebraically connected components are path connected; hence each valid semialgebraic component above is a singleton (both the coordinates and map normalized). Sampling every component therefore lists all configurations. Deduplicate exact algebraic tuples across the finitely many row subsets if desired, using standard exact comparisons. Coefficients are already determined by the kernel vector. This proves the candidate-list complexity.

For m=4 one can simplify further to the determinant of the square A(t) matrix and ordinary univariate root isolation. In the presence of a valid portrait configuration its determinant cannot be identically zero: by rank n−1, a nonzero cofactor vector persists near that configuration; if det A vanished identically, the kernel and coprime valid map would persist in an open parameter neighborhood, contradicting the hyperbolic rigidity argument. Thus all realizable normalized marked configurations are among at most O(d²) complex algebraic roots of a polynomial of degree O(d²), with exact witnessed candidates checked by the rank and resultant. This is the univariate special case of the general fixed-m method.

## 4. Scope and limitations

The algorithm of §2 genuinely solves the marked realization computation for a nontrivial hyperbolic subclass because no competing normalized map with the same branching portrait can exist. Theorem 2 solves the branching-data candidate list efficiency in a larger fixed-size subclass; it does not efficiently match an arbitrary given topological marking when several rational maps have that portrait. It also does not apply when some critical points are not postcritical marked points (then their positions are additional unknowns), or uniformly for growing m.

These are exact bit-complexity constructions in an explicitly degree-sized input model. They do not contradict the prior sparse/dense exact lower bounds, which use families with unbounded postcritical cardinality. They do not settle the full unrestricted K159. No principal Lean formalization is claimed.

## 5. Fixed total number of postcritical and critical points, allowing extra criticals

The candidate-list statement extends further. Replace the assumption on a fixed m=|P| containing all critical points by a fixed M=|P union Crit|, with P having at least three points and with all additional critical points distinctly labeled. Give the images of all M labels (images necessarily belong to P), their local degrees (e_i=1 for any noncritical marked point), and specify precisely the forward critical-orbit set P. The finite graph can check that last condition. The same sum of deficits 2d−2 holds, and now sum e_i=2d−2+M. Normalize three of the P points to 0,1,infinity.

The linear interpolation, cross-uniqueness (because M>=3), row-subset count and elimination use precisely the same proof, with M replacing m. There are still only 2(M−3) real variables for the unknown marked positions. Thus the fixed-dimension algebraic sampling procedure remains polynomial in d for fixed M. For the hyperbolic-orbifold realizations, rigidity fixes the normalized map and P along a connected valid component, and the other critical labels can take only finitely many positions among the actual critical points of that fixed map. Their positions cannot vary continuously on a connected component. Hence each valid component of hyperbolic type is a singleton. The orbifold type is determined by the stated finite critical-orbit portrait (take the least common multiple of ramification products along forward critical orbits, with infinity if unbounded). In particular one can restrict the theorem to hyperbolic type before sampling; flexible parabolic Lattès families are intentionally excluded here and were handled separately in the earlier affine/parabolic construction.

This proves polynomial-bit exact enumeration of all normalized branching-portrait realizations for any fixed total marked critical-plus-postcritical cardinality and hyperbolic orbifold. It is still not a polynomial-time marking recognition theorem, and the complexity exponent depends on M.
