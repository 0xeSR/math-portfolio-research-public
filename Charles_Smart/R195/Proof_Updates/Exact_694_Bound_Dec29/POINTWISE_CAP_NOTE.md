# R195: deterministic lower bound from the pointwise cap cubic identity
Scope: ordinary periodic convex-hull peeling and infinite-period limit as in R195 manuscript. Partial only, not a decision of 4/3.

Use exact stationary notation of the existing manuscript. For any fixed area A>0 the cap endpoints a,b determine width ell=b-a and midpoint m=(a+b)/2. With u=f'(b)-s and z=s-f'(a), differentiating fixed-area condition gives b_s=ell/(2u), a_s=ell/(2z). Also ell_A=(1/u+1/z)/ell. Thus m_s=ell² ell_A/4 for almost every unclipped cap. If clipping occurs the endpoint excess values agree at s±L/2 because residual periodicity and the identity Q(x)-sx=Q(x-s)-Q(s); both endpoints clip simultaneously, and ell=L, m=s. Hence always m_s≥ell² ell_A/4, including clipped cells. Midpoint m(s+L,A)=m(s,A)+L and m is monotone and continuous on each finite polygon's slope cells, so averaging yields (d/dA) E_s ell³≤12 (integrate a.e. and across cells). At A↓0, ell→0 for all slopes except finitely many old edge slopes, hence E_s ell³→0 by dominated convergence at finite L. Consequently E_{f,s} ell(A)^3≤12 A pointwise in A.

Fix κ=125/4394 and a nonnegative piecewise-constant function γ(A). Put φ_A(l)=1/l+κl²+γ(A)l³, for l>0. Its unique minimizer l0(A)>0 solves 2κl0³+3γ(A)l0⁴=1. Let ψ_A(j)=min_{0<l≤sqrt(D/j)} φ_A(l), D=2A/[u(1-u)]. The old tangent slope gap j and uniform within-gap coordinate u give precisely this cap-width upper bound (R195 inequality 16). For fixed A,u the function j ψ_A(j) is linear below j=D/l0², and above is
    j^(3/2)/sqrt(D) + κD + γ(A) D^(3/2) j^(-1/2).
It is convex because each nonlinear term is convex and the first derivatives match at the join; the latter follows from φ_A'(l0)=0. Therefore the two Jensen inequalities of R195 apply unchanged, first over old vertex jumps weighted by j/L, then by the perspective ψ_A(1/x). With v_L=E[N(f)]/L they yield
    (1+6κ) v_L + 12 E[γ(A) A]
        ≥ E_{A~Exp,U~Unif} min_{0<l≤sqrt(2A v_L/(U(1-U)))} φ_A(l).
The LHS uses the old moment E ell²≤6v_L and pointwise cubic moment. The RHS is nonincreasing in v_L.

For the strict certificate at v0=428/625, set t=sqrt A. On t∈[i/10,(i+1)/10), 0≤i≤11, choose l0 from [146,148,152,157,164,173,183,194,207,221,236,251]/100, and on t≥1.2 choose l0=260/100. Set γ(A)=(1-2κ l0³)/(3l0⁴)≥0 and ψ0=φ_A(l0); the last γ=0. The expected baseline minus cubic charge is integrated exactly by signed Taylor exp bounds at interval endpoints:
  ∫_a^b 2t e^{-t²}(ψ0−12γ t²)dt
  =ψ0(e^{-a²}−e^{-b²})−12γ((a²+1)e^{-a²}−(b²+1)e^{-b²}).
For a rectangle entirely below cap threshold 2v0 t²/[u(1-u)]≤l0², the excess integrand beyond baseline is
  e^{-t²}(2 sqrt(q/(2v0))+4κv0 t³/q+2γ(2v0/q)^(3/2)t⁴−2ψ0 t), q=u(1-u).
Use u∈(0,1/2), multiply by two. For each rectangle with mesh 1/6000 take monotone lower bounds for all positive terms and the exponential, upper bound for negative term, and max with zero. Omit partly included rectangles. Upper bound cap threshold via integer comparisons and integer square root. Taylor degree 21 for lower and 22 for upper of e^-x (x≥0), and integer floors/ceilings at 10^24 scale. The tail interval t≥1.2 cannot satisfy cap cutoff even at q=1/4, because 2v0*(1.2)^2> (2.6)^2/4; its baseline uses the exponential tail exactly. See pointwise_cap_certificate_6848.py for literal integer/rational algorithm and certificate_6848.log for the successful run.

The computed lower bound after subtracting the cubic charge strictly exceeds (1+6κ)v0. Monotonicity proves v_L>v0 for each finite period. The proven period approximation in R195 gives:
  **1/α₂ ≥ 428/625 = 0.6848.**
The previous upper bound 0.788623 is unchanged. This interval contains 3/4, so Q28 remains partial.

## Further mathematically explicit, not yet closed
At fixed width t, slope of old chord [a,a+t] differentiates as κcurv((a,a+t))/t, and chord cap area is 1/2∫_0^t u(t-u)dκcurv(a+u). This yields for widths t<L the exact slope-area tail
 P_{s,A~Exp}(ell≥t)=(Lt)^{-1}∫_period κcurv((a,a+t))exp(−A_t(a)) da.
This is curvature-Palm viewpoint with a uniformly shifted chord and displays directly the missing contribution of neighboring jumps. For periodic t<L, clipping doesn't affect chord interval chosen by slope in nearest copies; endpoints may lie at one clipping boundary only if both clipped or flat ties. No new bound near 3/4 obtained.

The centered shape kernel can be written as K(f,g)=L^(−1)e^(−Ld(f,g)) against centered vertex-coordinate measure, d(f,g)=sup(f−g). Duality gives d(f,g)=d(g†,f†)+m_g−m_f and polygon conjugation Jacobian J(f)=∏ jump_i/edge_length_i. Conditional dual reverse entropy or a likelihood-ratio martingale gives E log J≤0 (subject to finite-L log-integrability; follows from local finite Poisson counts and triple nondegeneracy). This is a promising additional jump/edge-dispersion constraint but is too weak alone to exclude 3/4 and is not used in the numeric bound.

## Further exact neighbor-gap certificate: v≥0.69
At a fixed old polygon f and uniform slope s, first-contact cap area A has Exp(1) law and contact horizontal coordinate x uniform on cap [a,b], conditional on f,s,A. This follows by the Poisson void formula and intensity dx dt of marks in intercept coordinates, with dA=ell dt. Remaining Poisson marks above the first cap, inside its horizontal interval, are independent Poisson strips. Rotation of the supporting line upward by slope increment δ about x sweeps, to the right **inside the original cap**, a triangular strip of area δ(b−x)^2/2. The first competing point in that strip bounds the right slope gap from above. Similarly rotating downward to the left sweeps δ(x−a)^2/2, independently. This argument uses only disjoint inside strips in one nearest-copy interval; possible periodic-copy ties shorten gaps, not lengthen. Consequently the new vertex slope-interval length J, chosen by uniform slope, is bounded by the sum of independent conditional exponentials of rates (x−a)^2/2 and (b−x)^2/2. With R=1/J and fresh independent E1,E2~Exp(1), U~Unif(0,1), we have stochastic domination
  R ≥_st ell² / T,  T=2E1/U² + 2E2/(1−U)²,
where T is independent of old cap width ell. By stationarity the old and new J distributions agree. In particular E R=v_L exactly (slope-biased jumps count all vertex orbits), and E ell²=6(v_L−P(N=1)/L).
For each r>0, convexity of the hinge in ell² gives
 E(R-r)_+ ≥ E(ell²/T-r)_+ ≥ E[(6(v_L−1/L)/T-r)_+].
In the infinite-period limit the previous certified vmin=428/625 supplies a uniform lower bound for this last expression using L*=6vmin in place of 6(v_L−1/L). Here dominated convergence for the elementary comparator holds because E(1/T)<∞, for example T≥2E1+2E2.
Conditional on U=u, the two summands of T are exponentials of rates a=u²/2 and b=(1−u)²/2. The direct triangle integration bound
 P(T<t |u)≥ab t²/2 exp(−max(a,b)t)
gives
 E[(L*/T-r)_+ |u] ≥ [ab L*/(2max(a,b))](1−exp(−max(a,b)L*/r)).
By symmetry integrate u∈(0,1/2) and multiply by two, where the integrand is L* u²/4 times [1−exp(−(1−u)²L*/(2r))]. The rational lower rectangle calculation in jump_tail_certificate.py evaluates this bound.
Next define F(r)=E_{A,U} min_{l≤sqrt(2Ar/(U(1-U)))} φ_A(l), same φ_A as pointwise certificate. Convexity follows by the perspective argument above. The first Jensen inequality can be kept unaveraged: indeed even its use is unnecessary, because direct slope sampling yields E F(R)≤(1+6κ)v_L+12Eγ(A)A. Let v0=0.69 and argue by contradiction v≤v0. The derivative of F exists on positive r by dominated convergence under the bounded piecewise gamma/κ and t density; its negative K(r) is
 K(r)=E[1/(2r) * (1/l−2κ l²−3γ(A) l³)_+], l=sqrt(2Ar/q), q=U(1-U).
F' is nondecreasing, K nonincreasing. The Jensen gap G(r)=F(r)-F(v_L)-F'(v_L)(r-v_L) is convex and nonnegative. Choose increasing thresholds r_i≥.8. If v_L≤v0 (or taking limits continuously as v_L→v≤v0), at r_i its derivative is at least K(v0)-K(r_i). Thus any cumulative nondecreasing certified slopes c_i≤K(v0)-K(r_i), c_0=0, yield G(r)≥Σ_i(c_i−c_{i-1})(r-r_i)_+. Taking limits through the finite periodic inequalities yields
 (1+6κ)v+12Eγ(A)A ≥ F(v0)+Σ_i(c_i−c_{i-1})E[(L*/T-r_i)_+]
where monotonicity F(v)≥F(v0) is used. Left side ≤(1+6κ)v0+12EγA.
The derivative integral for K(r), substituting A=t², is
  e^-t²/r [sqrt(q/(2r))−4 κ r t³/q−3γ(A)(2r/q)^(3/2)t⁴]_+.
Rectangular monotone lower/upper bounds (integer square roots and signed Taylor sums) give exact lower K(v0), exact upper K(r_i). Together with the same exact pointwise cubic lower rectangle calculation for F(v0)−12EγA and hinge estimates, the bound is strictly larger than (1+6κ)v0. See jump_tail_certificate.py and jump_tail_certificate.log, exact run PASS. Therefore
  **1/α₂ ≥ 69/100 = 0.69**.
The unchanged upper bound 0.788623 still leaves 3/4 in the interval. No full resolution.

## Weighted cap moment (not used in the certificate)
For concave cap height H(z)=line(z)-f(z), two-point insertion weighted by the area increment on [x,y] produces, for distinct-orbit edges,
 v_L minus same-orbit increment = 1/2 E ∫_a^b (z-a)(b-z)H(z)dz.
To see this, integrate Jacobian y-x over a≤x≤z≤y≤b, giving ell(z-a)(b-z)/2, cancel ell by the area coordinate. Nonnegative concave H on [a,b] decomposes into linear endpoint contributions plus tents; a tent of fractional apex position p has ratio I/(A ell²)=(1+p-p²)/6≤5/24 (linear contributions 1/6). Thus E[A ell²]≥(48/5)(v_L-1/L). Indeed the same-orbit increment is bounded by 1/L: insert point (x,y) at x∈period, y≥f(x); single-orbit output polygon is its repeated chord. It dominates f by convexity. Area increment A(x,y)=A_min(x)+L(y−f(x)), and its area contribution density is (A/L)e^-A dy, integrating ≤1/L² per x. This additional weighted moment permits adding −λ A ell², λ≥0, to the cap optimization with γ(A)≥0 coercive. Numerical optimization still fails to exclude .75; omitted from the strict .69 proof.

## Sharpened exact triangular-waiting certificate: v≥0.692
The last hinge integral admits a sharper fully rational beta evaluation. Conditional on U=u with rates a=u²/2, b=(1-u)²/2, expand exp(−a x−b y) over x,y≥0, x+y≤z. The degree-15 Taylor polynomial is a lower bound for the negative exponential, so
 P(T<z|u) ≥ ab Σ_{k=0}^{15} (-1)^k z^(k+2)/(k+2)! Σ_{j=0}^k a^j b^(k−j).
Integrating L* P(T<z)/z² over 0<z<L*/r and averaging U uniformly via the beta factorial integral with L*=6·0.69 (already certified) gives the rational hinge lower bound
 E[(L*/T-r)_+] ≥ L* Σ_{k=0}^{15} (-1)^k (L*/r)^(k+1)/[(k+1)(k+2)!] · Σ_{j=0}^k [(2j+2)!(2(k−j)+2)!]/[2^(k+2)(2k+5)!].
Replace hinge_lower by this exact expression, and test v0=173/250. The rest of the certificate is unchanged (positive hinge slopes from K(v0)−K(r_i), mesh 1/2000, same cubic cap optimization). The exact run PASSED; see jump_tail_certificate_692.py and log. Hence
 **1/α₂ ≥ 173/250 = 0.692.**
Still not a determination of comparison to 3/4. This value supersedes the preceding preliminary lower bounds.

## Weighted cap moment + jump Jensen gap: exact 0.694
Use the weighted area-moment constraint proved above, now in the rigorous bound: E[A ell²]≥(48/5)(v_L−1/L). Choose κ=257/5000, λ=6/625, and
 φ_A(l)=1/l+(κ−λ A)l²+γ(A)l³.
For t=sqrt A in consecutive bins [i/10,(i+1)/10), 0≤i≤29, select l0 from
 [144,146,150,155,163,172,182,193,206,221,228,232,236,242,248,256,265,276,290,310,337,380,393,405,416,427,438,449,460,471]/100.
For t≥3 choose final l0=471/100. Put γ(A)=(1−2(κ−λ A)l0³)/(3l0⁴), a linear function γ0+γ1 A. It is nonnegative on each bin by checking its left endpoint, and increasing. If κ−λ A<0, γ(A)>0 ensures coercivity and derivative numerator 2(κ−λ A)l³+3γ(A)l⁴−1 crosses zero only once, at l0; if κ−λ A≥0 the same is immediate. So φ_A decreases until l0, increases thereafter, and the old wedge min/perspective function F(r) remains convex: jψ(j) has a linear branch and j^(3/2)/sqrt D+(κ−λ A)D+γ(A)D^(3/2)j^(-1/2) branch, convex with matching derivatives, since the potentially negative middle term is constant in j.

As before the wedge gives E F(R)≤E φ_A(ell). The cap moment constraints and weighted moment give, passing to limit,
 E F(R) (limsup) ≤ (1+6κ−48λ/5)v+12Eγ(A)A.
The coefficient of v is positive; F is nonincreasing. Under contradiction v≤v0=.694 and previously certified vmin=.692, the same hinge Jensen-gap argument gives a lower bound for E F(R) ≥ F(v0)+Σ slope_i·E(6vmin/T−r_i)_+, with the cumulative derivatives K(v0)−K(r_i) as before. K derivative formula uses κ−λ A where κ previously appeared; unique-minimizer property makes positive part still valid. Integrals now involve only signed rational monomials in t. The baseline is
 ψ0(A)=4/(3l0)+(κ−λ A)l0²/3,
and the cubic charge 12γ(A)A makes a quadratic polynomial in A. Integrate these exactly on each bin using antiderivatives of 1,A,A² against exp(-A) and Taylor bounds at bin endpoints (degree 101 lower, degree 102 upper, up to A=9). The excess term integrand expands without approximation as
 e^-t²[2 sqrt(q/(2v0)) + (4κv0/q)t³ − (4λv0/q)t⁵ +2γ0(2v0/q)^(3/2)t⁴+2γ1(2v0/q)^(3/2)t⁶ −2ψ00 t−2ψ01 t³],
where ψ0=ψ00+ψ01 A. For every term rectangle lower bound uses monotone endpoints depending coefficient sign, with exact integer sqrt bounds. Derivative quadrature for K(r) analogously expands (before 1/r and e^-t²) as sqrt(q/(2r))−(4κr/q)t³+(4λr/q)t⁵−3γ0(2r/q)^(3/2)t⁴−3γ1(2r/q)^(3/2)t⁶. On active bins t≤1.2, κ−λ A>0, so entirely safe upper bound sqrt(q/(2r)) on the first u-bin that touches zero. No cap cutoff binds for t≥1.2 by testing all l0 bins. Use exact Taylor/beta hinge formula as for .692.
The weighted_jump_certificate_694.py run PASSED at mesh 1/1800, with positive rational margin about 0.00089145. Thus
  **1/α₂ ≥ 347/500 = 0.694.**
This is the strongest current exact bound in this packet. It does not resolve 4/3; upper bound 0.788623 unchanged.
