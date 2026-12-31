# K069: exact rational polygon with a fixed two-valued weight rule and genuinely aperiodic finite part

**Theorem (weighted exact polygon).** There is a fixed rational polygonal lozenge-tiling domain with one rhombic hole, and a fixed positive two-valued spatial edge-weight rule on it, for which at every exact integer mesh dilation the partition function is positive, but its logarithm has no conventional power-log asymptotic expansion through its finite term even after restriction to *any* infinite arithmetic progression of dilation indices. More precisely, there are fixed real constants and a fixed irrational filling fraction \(\epsilon_*\in(0,1)\) such that, after subtracting a finite ordinary combination of powers/logarithms of the dilation index, the remainder is the logarithm of a positive nonconstant discrete-Gaussian theta expression in \(n\epsilon_*\), plus \(o(1)\). All geometric coordinates are integral before dilation. The weights are 1 and a fixed real \(w>0\), independent of the scale. The weighted strip itself is a fixed polygonal subset of the domain. No microscopic oscillation, rounding, n-dependent weight, or varying geometry is used.

**Scope:** this is a negative answer to a universal ordinary power-log expansion for weighted dimers in fixed polygons, stronger than a parity-only example. It does **not** establish aperiodicity for unweighted rational polygons or settle the general theta/quasiperiodic all-order expansion problem. Kenyon, *Lectures on dimers*, arXiv:0910.3129v1, §12 item 2, p.54, asks about a general polygon's partition asymptotic series, with Figure 16 as example; the uniform special case remains separate. The proof below uses the exact prior rhombic-hole enumeration in the K069 manuscript and the published continuous multicut asymptotic theorem of Borot–Guionnet (2024), not a new multicut theorem.

## 1. Fixed domain, fixed spatial weights, and exact flux tilt

Use triangular lattice coordinates with edges in directions (1,0), (0,1), (1,1). For a fixed sufficiently large integer K, put m=Kn, A=2m−n, B=2m+n. The region is the outer polygon

    [-B,A]^2 ∩ {|x−y|≤B}

with the interior of the rhombus [-m−n,−n] × [−n,m−n] removed. This is exactly the nth dilation of one integral polygon, and is the geometric example in K069/main.tex §Why a polygon need not have a single series. Fix the oriented diagonal cuts y−x=d running from the exterior side x=−B to the hole side x=−m−n, for d=m,m+1,…,2m−1. Both endpoints lie on the specified domain boundaries. A lozenge crossing a cut is the square rhombus formed by the two unit triangles sharing a (1,1)-direction edge in the cut. Assign weight w=e^t to every such lozenge and 1 to all others. Equivalently this is a fixed positive spatial rule in the physical parallelogram −(2K+1)≤x<−(K+1), K≤y−x<2K, applied to that one lozenge orientation and using its lower corner for the half-open convention. Each cut contains m elementary shared edges. No lozenge crosses two of the cuts.

Let k_d count the lozenges crossing cut d in a tiling. Then k_d=k_m for every d. Indeed orient dual dimer edges black-to-white. At each unit triangle the matching has divergence +1 or −1 depending on its color. Between cuts d and d+1 the subregion is the parallelogram bounded by these cuts and the two physical boundary sides x=−B,−m−n. It consists of m fundamental rhombi, each split into one black and one white triangle. Its total divergence is zero. The other two sides are actual exterior/hole boundaries, across which no matching edge runs. On a cut all crossed elementary edges have the same relative color orientation, so the signed flux on the two opposite cut sides is exactly k_d−k_(d+1), up to one common sign. It vanishes. Thus the number of weighted lozenges is exactly m k_m, not merely asymptotically proportional to it.

The prior exact section count at d=m uses section sites ℓ=1,…,3m and forced hole sites H={m+1,…,2m}. After deleting H, X is any n-subset of S={1,…,m}∪{2m+1,…,3m}; the first block comprises precisely the lozenges crossing the selected cut segment. Thus k_m=|X∩[1,m]|. The exact weighted partition function equals

    Z_(n,t)=P_(m,n) Σ_{X⊂S, |X|=n} Δ(X)^2 ∏_{ℓ∈X}[(ℓ)_m(3m+1−ℓ)_m(m+1−ℓ)_m²] exp(t m |X∩[1,m]|),

where (u)_m is the rising factorial and

    P_(m,n)=D(m)^6 D(5m) D(3m)^3 / [D(4m)^2 D(2m)^4 D(m+n) D(3m+n)],
    D(j)=G_B(j+1).

This count is positive for every n. The tilt is not an additional unproved enumeration: it is constant on each section sector by the flux argument, and multiplies the established unweighted sector count by exactly the displayed factor.

## 2. Exact determinant and exponentially accurate continuous reduction

Let x_j=(j+1/2)/m, j=0,…,m−1, let z_j^±=±(3/2−x_j), and put

    W_m(x)=∏_{j=0}^{m−1}(x+x_j)(3−x+x_j)(1−x+x_j)^2.

The discrete mass measure ν_(m,t) has mass W_m(x_j)/m times exp(tm) on z_j^− and W_m(x_j)/m on z_j^+. Cauchy–Binet in the monomials z^0,…,z^(n−1), with the affine scaling from ℓ to z, gives exactly

    Z_(n,t)=P_(m,n) m^(n²+4mn) H_(n,t),
    H_(n,t)=det[∫ z^(p+q) dν_(m,t)(z)]_(0≤p,q<n).

Set f(x)=∫_0^1 log[(x+s)(3−x+s)(1−x+s)^2] ds. It is strictly concave, f′ tends to +∞ at 0 and −∞ at 1, and it has a unique nondegenerate maximum x_*∈(0,1). Write z_*=3/2−x_*. Select fixed small symmetric disjoint intervals I_± around ±z_* inside the two node intervals, small enough that −f(3/2−|z|) is analytic and has strictly positive second derivative on each. Put I=I_−∪I_+. Define

    Q_(m,t)(z)=−m^−1 log W_m(3/2−|z|)−t 1_(z<0),  z∈I.

Absolute value here means z or −z on its respective disconnected complex neighborhood, so this is real analytic on each interval. On a fixed complex neighborhood of I it has the full uniform midpoint Euler–Maclaurin expansion

    Q_(m,t)=Q_t + Σ_{j≥1}m^(−2j)Q_(2j),
    Q_t(z)=−f(3/2−|z|)−t 1_(z<0),

with remainder O(m^(−2J−2)) after J terms (subintervals away from logarithmic singularities).

We claim, for sufficiently large fixed K and |t|≤t₀ sufficiently small,

    log H_(n,t)=log[(1/n!)∫_(I^n) Δ(z)^2∏_i exp(−m Q_(m,t)(z_i)) dz_i]+O(e^(−c m)).        (1)

This is the prior K069 quadrature lemma adapted to both intervals without even/odd splitting; the details are included to avoid relying on a symmetry that the tilt breaks. Compare quadratic forms on real polynomials p(z) of degree <n. Uniformly on x∈[0,1], m^−1log W_m(x)=f(x)+O(log(m+1)/m) by monotonicity on the singular endpoint factors and splitting off the first midpoint cell. Outside the two chosen intervals the weight loses a fixed factor e^(−η m) relative to the maximum; this remains after the tilt if |t|<η/8. For each interval use its x-coordinate, where the lattice is a midpoint grid and the Jacobian |dz/dx| is one. Move endpoints by O(1/m) to mesh integers, then integrate the function

    F_±(x)=exp(tm 1_(±=−)) W_m(x) p(±(3/2−x))²

against −π tan(π m x)/(2π i) around a fixed thin rectangle. Its residues equal the midpoint sum with factor 1/m. On the horizontal sides the tangent kernel differs from its constant limiting values by O(exp(−2πmδ)); the modulus of W_m loses at most exp(Cmδ²+O(1)) relative to its real-axis value, by analyticity and reality. Choose fixed δ so 2πδ>Cδ². On the vertical sides there is a fixed loss from the real maximum, since endpoints are away from x_*. Returning the real integration endpoints to the fixed intervals only contributes the same exponentially small loss. These estimates and the discarded outside-node terms bound the absolute quadratic-form error by

    C exp(m(f(x_*)−η′)) sup_(z∈Q)|p(z)|²

for a fixed compact complex Q and η′>0 (decrease t₀). The continuous form is at least c exp(m(f(x_*)−η′/3))∫_J |p|² over a small fixed real interval J inside the positive well around z_*. Polynomial norm comparison on Q gives sup_Q|p|²≤C₁^(n+1)∫_J|p|², by expanding in Legendre polynomials and their three-term recurrence. Since n/m=1/K is sufficiently small, the relative error is O(e^(−c m)), uniformly in all p. Comparing the conjugated positive Gram matrices gives every eigenvalue in 1+O(e^(−c m)), so their logarithmic determinant error is O(n e^(−c m)), absorbed in the exponential. Andreief's identity gives the continuous determinant as the integral in (1). This proof treats both weights and both intervals simultaneously.

## 3. Regular two-band equilibrium and an irrational filling by a fixed weight choice

Use the normalized probability equilibrium measure μ maximizing

    E_t(μ)=∬log|x−y|dμ(x)dμ(y)−K∫Q_t dμ,      μ(I)=1.

Equivalently write σ=μ/K, a measure of total mass τ=1/K, and maximize the same unnormalized functional ∬log|x−y|dσ dσ−∫Q_t dσ. The original Q_t has a strictly convex analytic well on each of I_±, uniformly in the constant tilt t. At t=0 uniqueness of the equilibrium (strict concavity of logarithmic energy on fixed total mass) and reflection give masses τ/2 in both intervals. For |t| small, weak continuity of equilibrium follows by compactness, upper semicontinuity of log energy and uniqueness; the linear perturbation in t is uniformly bounded. Because I_± are separated, the two masses remain in (τ/3,2τ/3) after reducing t₀.

Condition on the other equilibrium component: on I_± the local equilibrium of mass p_± sees potential

    Q_eff,±(z)=Q_t(z)−2∫_(I_∓)log|z−y|dσ(y).

Its second derivative is Q_t″+2∫(z−y)^−2dσ(y)>c>0. The cross term is real analytic on a common complex neighborhood, with all fixed derivatives O(τ) because of separation. Each effective potential therefore has a nondegenerate minimum near its original well. For sufficiently small τ its one-band equilibrium of fixed mass p_±<τ is regular and has support strictly within I_±. For completeness, for any analytic strictly convex effective potential U near the original well, solve in center c and squared half-width d² the equations

    ⟨U′(c+d cosθ)⟩=0,  ⟨d cosθ U′(c+d cosθ)⟩=2p,

where ⟨·⟩ is the average on θ∈[0,π]. At p=0 the solution is c at the nondegenerate minimum and d=0; the derivative matrix in (c,d²) is triangular with nonzero diagonal U″(c), U″(c)/2. Hence a uniform small-p solution has d²=4p/U″(c)+O(p²). The equilibrium density is S(z)√((c+d−z)(z−c+d))/(2π) on this band, with S(z)=⟨(U′(z)−U′(c+d cosθ))/(z−c−d cosθ)⟩ positive by strict convexity. Its Cauchy transform and the strict Euler inequality off the band follow from the usual one-cut formula G=(U′−S√((z−c)^2−d²))/2; alternatively verify by the jump and the expansion at infinity. Thus the global two-band equilibrium is off-critical with four soft edges and the effective-potential equality set exactly its two bands. This verifies Borot–Guionnet Hypothesis 1.1, including strict off-support inequality. Hypothesis 1.3 holds on the union of two disconnected complex neighborhoods of I (holomorphic potential, midpoint expansion), and confinement is automatic on compact I.

Write ε(t)=μ_t(I_−). It is continuous and strictly increasing near t=0. Monotonicity follows directly by comparing the two optimality inequalities at t and t′>t, since the objective is E_0+Kt μ(I_−). For strictness, suppose their masses equal. On measures with the common fixed masses the two objectives differ by one constant, and strict concavity forces the same measure. But then the Euler equalities on its two positive-mass bands would hold at both t and t′. The effective global Euler constant on the positive (untilted) band would remain unchanged, while its value on the negative band would shift by K(t′−t)≠0, contradiction. Thus ε(t) maps a nonempty interval about zero onto a nonempty interval about 1/2. Choose once and for all an irrational ε_* in this interval, and choose the unique corresponding t. This defines one fixed real w=e^t. There is no n dependence, and no number-theoretic claim about the filling at a particular rational w.

## 4. Published multicut theorem and the exact nonperiodic obstruction

Apply Gaëtan Borot and Alice Guionnet, *Asymptotic expansion of β matrix models in the multi-cut regime*, Forum of Mathematics, Sigma **12** (2024), e13, DOI https://doi.org/10.1017/fms.2023.129; primary full text https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/asymptotic-expansion-of-beta-matrix-models-in-the-multicut-regime/058A845F012888985503D86AF99D63F5 ; arXiv:1303.1045. Theorem 1.5, equations (1.19), (1.21)–(1.23), applies to the continuous partition with N=n, β=2 and V_(n)=K Q_(Kn,t), with its full analytic expansion in 1/n as verified in §2 (the equilibrium is determined by V^{0}=K Q_t, not by an n-dependent filling). Their theta characteristic is −n ε_* (or −n(1−ε_*) if the bands are numbered oppositely), and their quadratic Hessian is strictly negative in the single unconstrained filling direction. In particular retaining terms through order zero in their expansion gives, for fixed positive a and real b and a finite usual power-log expression L_n,

    log[(1/n!)∫_(I^n) Δ(z)^2∏exp(−m Q_(m,t)(z_i)) dz_i]
       = L_n+log Θ(n ε_*)+O(1/n),
    Θ(u)=Σ_(j∈Z) exp(−a(j−u)^2+b(j−u)).                 (2)

The fixed-filling prefactor in (1.19) is a fixed ordinary series evaluated at ε_*, not at a rounded filling; the leading differential operator T^{0}=1. Dividing the ordered integral by n! adds only its Stirling series to L_n. We have kept the possible fixed linear coefficient b rather than claiming it vanishes at β=2. The positivity and periodic continuity of Θ ensure it is bounded away from zero, so the relative O(1/n) error is also logarithmic. The exact factor P_(m,n) m^(n²+4mn) in §2 has a conventional power-log expansion by the Barnes asymptotic at fixed positive multiples of n and the exact elementary exponent. Thus (1)–(2) give

    log Z_(n,t)=L'_n+log Θ(n ε_*)+O(1/n)                 (3)

where L'_n is another *fixed-coefficient* finite combination of powers/logarithms through constant order (with any omitted ordinary terms o(1)).

The theta is nonconstant. Complete the square with shift b/(2a) and use Poisson summation on the Gaussian:

    Θ(u)=e^(b²/4a)√(π/a) Σ_(l∈Z) e^(−π² l²/a) e^(2π i l(u+b/(2a))).

The first Fourier coefficient has nonzero modulus. Consequently log Θ is a nonconstant continuous periodic real function. Because ε_* is irrational, on every progression n=n₀+qj, q≥1, the values n ε_* mod 1 are dense in the circle (Kronecker's elementary irrational-rotation theorem). There are two subsequences on that progression with different log Θ limits. No ordinary power-log asymptotic expansion of log Z through the constant term can hold: all unbounded leading terms must agree with those of L'_n by successive dominant-term comparison, and the remaining O(1) term has no limit. This continues to rule out arbitrary fixed fractional powers and finite residue-class refinements. It does not rule out a quasiperiodic/theta-coefficient expansion, which (2) actually supplies in this regular example.

AI-assisted written proof, using primary published continuous theorem and established K069 finite section enumeration. No claim of new matrix-model asymptotics, unweighted rational polygon aperiodicity, end-to-end Lean verification, or complete resolution of every interpretation of Kenyon's broad arbitrary-polygon question.

## 5. Independent exact finite weighted checks

`verify_K069_weighted_strip.py` constructs the actual triangular-cell adjacency matrix, weights every strip-crossing lozenge by w=2 or 3, and compares its exact Bareiss determinant with the alternative single-cut weighting w^m and the direct weighted section sum. All 20 combinations 1≤n≤m≤4 and w∈{2,3} passed exactly; the script also checks the expected m² weighted strip edges and m single-cut edges. The tests are supporting finite validation of the geometry/flux and finite count; they are not substitutes for the general proof or the asymptotic theorem.
