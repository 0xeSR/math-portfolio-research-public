# K159 — exponential sparse exact-coefficient output obstruction

## Exact scope and source

Cannon–Floyd–Kenyon–Parry, *Constructing rational maps from subdivision rules*, Question 5.1, p.24, asks for an efficient procedure to construct a rational realization of a critically finite branched map ([original PDF](https://personal.math.vt.edu/wfloyd/research/papers/ratsub.pdf)). K159's prior manuscript established an exponential degree lower bound for exact dense algebraic output. The present independent written proof strengthens that lower bound to **any explicitly listed sparse univariate rational polynomial defining the normalized coefficient**, with no upper bound on its degree or on exponent-encoding size. This rules out even lacunary polynomial representations for the standard affine normalization of these realizable quadratic maps. It is **not** a lower bound on arithmetic circuits or general implicit multivariate/succinct algebraic output, nor on approximate realization or arbitrary non-normalized coefficient encodings.

## Theorem

For every integer j≥4, let S_0(X)=1, S_(r+1)(X)=1+X S_r(X)^2, R_j(X)=S_(j+1)(X)+S_j(X). Let c_j be any root of R_j. Every nonzero rational polynomial P(X) with P(c_j)=0 has at least

    2^floor((j−4)/2) + 1

nonzero monomials. This holds whether or not P is the defining irreducible polynomial, whether or not P has arbitrarily large degree, and irrespective of the bit size of its exponents. Consequently the prior O(j)-cell realizable family of marked quadratic portraits requiring the normalized parameter c_j has exponential output length in any explicit list of nonzero monomials of a univariate rational annihilating polynomial. With indexed incidence lists as prior, the input bit count is O(j log(j+2)), so this is still superpolynomial in that input bit count.

## Proof

First note R_0(X)=2+X. All R_j have constant term 2 and leading coefficient 1. Modulo 2,
    R_(j+1) = X R_j^2,
so R_j has degree 2^(j+1)−1 and reduces to its leading monomial. Eisenstein at 2 proves irreducibility over Q, as in the prior K159 theorem.

It suffices to prove R_j(−t) has exponentially many *distinct positive real* roots, all in (19/10,2). Indeed if P(c_j)=0, irreducibility implies R_j divides P over Q; P(−t) then has these positive roots. Descartes' rule of signs, ignoring zero coefficients, bounds the total number of positive roots with multiplicity by the number of nonzero coefficients minus one. This will yield the claimed bound even for sparse multiples of arbitrary degree.

Put t_0=19/10 and f_(−t)(x)=x²−t for t∈[t_0,2]. Let

    y_0(t)=(sqrt(1+4t)−1)/2,
    b(t)=1+y_0(t).

Thus y_0(t)∈(0,1], f_(−t)(y_0)=−y_0, f_(−t)(−y_0)=−y_0, and b(t) is the positive fixed point of f_(−t). Define two continuous inverse blocks on I=[−1,1]:

    H_t^±(x) = ±sqrt(t−sqrt(t+x)).

Each is a twofold inverse branch, since f_(−t)(H_t^±(x))=−sqrt(t+x) and f_(−t)(−sqrt(t+x))=x. These expressions are real on the entire t interval and I:
    t+x≥9/10>0,
    t−sqrt(t+x)≥19/10−sqrt(3)>0.
Moreover t−sqrt(t+x)≤t−sqrt(t−1)≤1. The last inequality follows because 19/10≤t≤2 implies t−1∈[0,1], so sqrt(t−1)≥t−1. Hence both H branches map I into I and their respective images lie strictly in the positive/negative half of I. Each H_t^± is injective. Every intermediate backward value −sqrt(t+x) lies in [−sqrt(3),0)⊂(−t,0).

For m=floor((j−4)/2), compose m arbitrary H_t^± blocks starting at y_0(t). This gives 2^m continuous functions x_w(t)∈I indexed by the sign words w of length m. For any fixed t they are pairwise distinct: different last signs have opposite sign, and when last signs agree injectivity reduces the question to the preceding blocks.

Let L=j−1−2m, which is 3 or 4. Append L positive inverse choices U_t(x)=sqrt(t+x), giving

    z_w(t)=U_t^L(x_w(t)).

These functions are continuous throughout [t_0,2]; they are pairwise distinct at each fixed t by strict monotonicity of U_t. Three positive steps already guarantee z_w(t_0)>t_0²−t_0=171/100: U_(t_0)(−1)=sqrt(9/10)>9/10; the second step exceeds sqrt(28/10)>5/3; the third exceeds sqrt(19/10+5/3)>171/100 (square both positive sides). If L=4, a further positive step remains >171/100 since sqrt(19/10+171/100)>171/100. At t=2, starting at most 1<2 and applying U_2 repeatedly gives z_w(2)<2 because U_2 maps every x<2 in its domain to <2. Therefore

    t ↦ t²−t−z_w(t)

is continuous, negative at t_0 and positive at 2. By the intermediate-value theorem it has a root t_w∈(t_0,2). The choices t_w are distinct across words, because if t coincided, the values z_w(t) would coincide (=t²−t), contradicting injectivity/disjoint branch images.

At each such root, the critical orbit F_r=f_(−t)^r(0) satisfies F_2=t²−t=z_w(t), and after exactly j−1 backward inversions canceled by forward iteration, F_(j+1)=y_0(t). Hence F_(j+2)=−y_0(t) and F_(j+2)+F_(j+1)=0. Since F_(r+1)=c S_r(c) with c=−t≠0, this is precisely R_j(−t)=0. It also forces the first fixed-point entry to be F_(j+2): F_(j+1)=y_0>0 is not fixed, and all earlier repeats would mean the orbit had already entered a cycle, which could not later become fixed without already being fixed. Thus these are real conjugate parameters of the same specified exact critical-orbit portrait.

This proves the 2^m distinct positive roots of R_j(−t), and Descartes now proves the all-sparse-polynomial lower bound asserted above.

## Verification and boundaries

The proof is exact and finite (Eisenstein + elementary real branch maps + IVT + Descartes). The prior Lean file verifies the Eisenstein component only. The new IVT/Descartes argument has not been formalized end-to-end. No claims of actual complexity hardness beyond output size are made. In particular R_j already has an O(j)-arithmetic-circuit recurrence, and the prior manuscript's monotone branch choice gives a polynomial-precision approximation to one selected root. A compressed arithmetic circuit need not list its exponentially many nonzero monomials. The result strengthens the source response substantially but does not decide efficiency in those richer models.

## Quantitative strengthening: simple separated roots and succinct branch selectors

These exponentially many real roots can themselves be selected and approximated efficiently from their sign words, sharpening exactly the output/precision distinction.

On t∈[19/10,2] and x∈I put r=sqrt(t+x) and h=sqrt(t−r). Then r≥9/10, r<2 and 2/5<h≤1 (indeed 19/10−sqrt(3)>4/25). Direct differentiation gives

    |∂_x H_t^±|=1/(4rh)∈[1/8,25/36],
    |∂_t H_t^±|=|1−1/(2r)|/(2h) ≤ 5/4.

The t-Lipschitz constant of y_0 is at most 1. Since (25/36)*5+5/4<5, every x_w(t) is 5-Lipschitz uniformly in m. For the positive inverse U_t, both partial derivatives equal 1/(2sqrt(t+x)). In the first appended step this is ≤5/9; in the second and later steps it is ≤3/10, because after the first step the input exceeds 9/10 and the subsequent root exceeds 5/3. Thus the successive t-Lipschitz constants are bounded by 10/3, 13/10, 69/100, and (if needed) 507/1000. For L=3 or 4, z_w is therefore 1-Lipschitz. In particular B_w=t²−t−z_w satisfies, for t>s,

    9/5*(t−s) ≤ B_w(t)−B_w(s) ≤ 4*(t−s).

Every selected root is unique (and simple since the derivative exists and is strictly positive). For two different sign words w,v take the last position where their signs differ; outputs there have opposite signs and differ by at least 4/5. All subsequent common H blocks have derivative magnitude ≥1/8, and U steps have derivative ≥1/4 since all inputs are <b(t)≤2. For m≥1 this proves

    |z_w(t)−z_v(t)| ≥ (4/5)*8^{−(m−1)}*4^{−L},

for every t, and their two roots are separated by at least a quarter of this quantity by the 4-Lipschitz bound on B_v.

There is also an explicit gap to all *other real roots* of R_j. The sign-word construction gives |F_r(t_w)|>2/5 for 1≤r≤j+2 and |F_r(t_w)|≤2, where now F_r(t)=f_(−t)^r(0). To avoid the endpoints of the t interval, note B_w(t_0)< 171/100−sqrt(107/30)<−1/10; B_w(2)≥4^{−L}≥1/256 since 2−U_2(x)≥(2−x)/4 and x_w(2)≤1. The B_w upper Lipschitz constant 4 implies t_w−t_0>1/40 and 2−t_w≥1/1024.

Choose a dyadic or rational δ_j≤(1/100)6^{−(j+3)}, with bit length O(j). If |t−t_w|≤δ_j, induct on r using

    |F_(r+1)(t)−F_(r+1)(t_w)| ≤ 6|F_r(t)−F_r(t_w)| + |t−t_w|.

Indeed both orbit values have modulus <3 by the induction, because the resulting geometric bound is at most 1/100 for r≤j+2. Thus all signs match the selected orbit, and t is inside (t_0,2). If R_j(−t)=0, F_(j+2)(t)=−F_(j+1)(t) is a fixed point, necessarily the negative fixed point by sign retention. Hence F_(j+1)(t)=y_0(t). Following the retained signs of F_j(t),…,F_2(t) determines precisely w's two-step inverse blocks and its L positive terminal inverses. Thus B_w(t)=0, forcing t=t_w. The δ_j neighborhood isolates this real root even among unselected real roots of the full polynomial.

To compute t_w to p bits, bisect [19/10,2]. Evaluate B_w via directed interval square roots to absolute error <2^{−p−4}; the uniform positivity of all radicands (including a fixed small enlargement of the admissible ranges) bounds every square-root error amplification by an absolute constant. Taking O(j+p) dyadic working bits suffices across O(j) nested operations; alternatively the derivative bounds above give uniform contraction for the completed blocks. If B interval straddles zero, its small width and the lower gap 9/5 give a certified root enclosure immediately; otherwise continue bisection for O(p+1) steps. Integer square-root bounds and dyadic arithmetic cost polynomial time in j+p. To obtain a polynomial-bit isolating rational interval for the chosen real root of R_j, run this procedure to error δ_j/8 and return a δ_j/4 neighborhood of the approximate center. It includes exactly the selected real root, by the isolation proof. Each word has O(j) bits, and the recurrence R_j uses O(j) arithmetic gates. These are explicit efficient *succinct* selectors, whereas every explicitly listed polynomial representing this same root (even arbitrary sparse multiple) is exponentially large.

The new quantitative conclusions concern the constructed normalized quadratic family only; no general numerical-realization complexity claim is made.
