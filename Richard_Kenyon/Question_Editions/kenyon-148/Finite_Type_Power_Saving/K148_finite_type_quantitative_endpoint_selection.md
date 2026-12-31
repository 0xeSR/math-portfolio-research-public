# K148: power-saving finite-type endpoint pressure and Liouville-versus-finite-type subsequential selection

**Independently reviewed new partial theorem; not an end-to-end Lean proof nor full scalar-cluster classification.** The original source Kenyon–Prause, *The genus-zero five-vertex model*, arXiv:2101.04195v3 §§2.1–2.2, asks about Gibbs/torus limits. We work only in the remaining small-r periodic zero-field ensemble, with positive fixed finite product periods 0<A_i B_j<1 and compatible side lengths N. Use notations, exact finite contour formula, stochastic trace and reviewed arc estimates from `../Two_Period_Zero_Field_Selection/K148_two_period_upper.md` (called U below), and rational-lane resonance-window lower theorem from `../Sharp_Rational_Pressure/K148_sharp_rational_denominator_pressure.md` §4 (called L below).

Define v0=av(1/B)/av A and v1=av B/av(1/A). Assume endpoint i satisfies the finite-type Diophantine condition

    dist(q v_i, Z) >= c q^{-nu}, q=1,2,...,      (DT)

for some fixed c>0 and finite nu>=1. Put tau=1/[1000(nu+1)], a=tau/3. Then along any sequence m_N/N→i,

    log^+ W_{m_N} = O(N^{1/2-a}).

The same power upper bound holds uniformly on any compact interior slope interval without any arithmetic hypothesis. These estimates are uniform over sectors in the following useful sequential sense: if every limit in a compact set K of s=m/N is interior or is a finite-type endpoint with a common nu, then sup over s∈K obeys the power bound. Fixed arrays and phase periods remain unchanged. In particular, if v0 is Liouville and v1 finite type, the zero-field laws have a pure all-west subsequential limit. The reversed assumptions give pure all-north subsequential limit. This is new per-array subsequential selection, but neither assures convergence on all N nor determines all cluster laws for generic irrational arrays.

## 1. Sector reduction and explicit deficit rate

As in U, h=min(s,1-s), t=k/N, t0 the stochastic characteristic winding, delta=(t0-t)_+, e=(t-t0)_+. Restrict to sectors Z_{m,k}>=1, since other sectors have zero positive log. For h→0 the stochastic row-law argument in U §1 gives the quantitative refinement

    delta/h <= C[h + sqrt(log N/N)].

Near endpoint 0, given incoming particles and their gaps, short east displacement scans have independent exponential tails uniformly in rows and phases; their weighted increments in F0(x+1)-F0(x)=A_{x+1} have conditional expected increment <=1/B_j per particle. For the sum over N rows and m particles, conditional exponential-moment iteration bounds the upper deviation of its average by exp(-c Nm u²) for 0<=u<=u_* and by exp(-c' Nm) if u>=u_* fixed. Indeed each centered trial with uniformly bounded exponential moment has conditional mgf <=exp(C lambda²) for lambda sufficiently small, and the conditional product bound over the disjoint incoming gaps then iterates over rows. Summing over no more than N^m starts and using Z>=1 gives u<=C sqrt(log N/N). The periodic corrector telescopes on torus return just as in U §1, so u may be taken as a fixed constant times ((1-t)/h-v0)_+. Since t0=1-v0 h+O(h²), the displayed bound follows. The hole argument near endpoint 1 uses the independent Bernoulli dominating-from-below tested/untested bits and the analogous bounded conditional lower-tail mgf with weight F1(x+1)-F1(x)=1/A_x. It gives the same quantitative bound via t0=v1 h+O(h²). Also e=O(h) from t<=1-s. For h bounded away zero, U §1 excludes Z>=1 along sequences separated from t0, so delta,e→0.

In the following we use the explicit error bounds contained in U §§5–6, not merely the stated qualitative o(sqrt(N)). For the critical contour level b>=0 chosen there (b=0 if e>=0, otherwise positive at the zero imaginary row exponent meeting point), its reference log modulus is

    N² F_s(b) + O(1+e sqrt(N/h)),       F_s(b)<=0.        (1)

Here and below bounded-away-zero h, interior t→t0 is handled by the same contour estimates. The O(1) is the bounded total variation of the smooth parts of the phase derivative in the reference grid estimate of U §5, after grouping any additional collision pairs. The only singular excess component is at b=0 and its total quadrature contribution is O(e sqrt(N/h)), explicitly proved there by square-root local integration and dyadic annular variation. Root prefactors are polynomial in N times integrable fixed normalized-offset square-root singularities (U §6); hence add O(log N). The two arc classes have increasing losses D at small phases, with

    D(y)>= c sqrt(h) y^{3/2}     for y<=c' h,
    D(y)>= c y²                 globally,
    D(y)>= c e sqrt(y/h)        for b=0 and y<=c'h,

where y=|phase| in h coordinates. The last bound extends as a lower bound at a fixed small phase to later near-origin portions by the derivative sign in U. Constants may depend on fixed lists. All formulations are sequential and require that h→0 or t→t0 with h bounded away zero as already ensured.

## 2. Negative contour shift when excess is comparatively large

This new step is needed for a genuine polynomial saving on large h. The previous critical-contour error (1) alone could be as large as sqrt(N)/sqrt(log N) if h decays slowly. Consider h>=N^{-1/2+tau}, e>h N^{-tau}, delta=0. Use the slightly subcritical contour

    b=-h N^{-2tau}.

The transformed variables and analytic functions in U §3 are
    L_h(u)=h log u-av_i log(1+C_i u),
    J_h(u)=av_j log(1+u/a_j)-l log u,
    l=l0-epsilon e,
with epsilon=+1 near endpoint 0 and epsilon=-1 in the inverted coordinates near endpoint 1. The positive real critical point u0 solves h=S_C(u0), and
    L_h'(u)=-(u-u0)U(u)/u,
    K=dJ_h/dL_h=K0(u)-epsilon e/[(u-u0)U(u)], K0=-V/U.
Here u0≍h for 0<h<=1/2, U(u0)>0 is uniformly bounded and bounded away zero, and epsilon K0'(u0)>c0 by strict separated row/column poles (U §3). Real analyticity and the uniform local expansion in v=u/u0 yield two positive phase-zero roots u_-<u0<u_+ with

    |u_±-u0|≍sqrt(h|b|)=h N^{-tau},
    log(u_+/u_-)≍sqrt(|b|/h)=N^{-tau}.

For clarity these are exact local continuations of the two branches of the positive real maximum of L_h: the Taylor expansion at the critical point in v has quadratic coefficient comparable to -h, with all relevant derivatives divided by h bounded uniformly, for h in (0,1/2]. The chosen b/h→0, so the positive root estimates apply.

The signed exponent difference across the gap is strictly positive:
    epsilon (Re J_h(u_+)-Re J_h(u_-))
       = epsilon∫_{u_-}^{u_+} (K0(u)-K0(u0))L_h'(u)du + e log(u_+/u_-)
       >= c e sqrt(|b|/h) - C sqrt(h)|b|^{3/2}
       >= c' e N^{-tau}.
Indeed the constant K0(u0) term integrates to zero because the two endpoints have equal L_h; on the integration interval |K0-K0(u0)|<=C|u-u0| and |L_h'|<=C|u-u0|/h, giving the error term. The error/gain ratio is at most C h |b|/e <= C h N^{-tau}→0. The sign epsilon is exactly that of the original outer minus inner reference (inversion reverses radii and switches phase groups).

The exponent separation from the phase-zero endpoints persists throughout each appropriate arc. In the small critical neighborhood write
    epsilon Im K0(u)=Im u[P0+O(|u-u0|)], P0>c0,
    epsilon Im(K-K0)=e Im u/[U(u0)|u-u0|²]+O(e Im u).
For u in the upper half-plane this is positive for sufficiently small neighborhood and large N, because e→0 when h stays positive along Z>=1 sequences, and e=O(h) when h→0. Thus the loss grows as phase increases from each positive real endpoint on its branch, on the near-critical portion. The monotone-radius contour parametrization from U §§2,5 remains valid at b<0; there is a missing radial interval between these two positive real roots, not a connection between the branches. The upper phase-zero roots lie on the real line, both its conjugate joins on their own branch. Additional negative-pole branch transitions away from u0 are handled by the same grouped-collision argument: the limiting level is lambda0, and none of those nonedge collisions can be at phase zero by U §5. More explicitly the phase derivative with log radius is still (a²+b_im²)/b_im<0, since this identity does not depend on level sign; the real level/angle monotonicity gives the two split main arcs. The previous global phase counts remain unchanged, since moving the level below lambda0 separates the two main phase-zero roots without changing the lengths of the outer and inner phase ranges. Away from the critical neighborhood, the compactness and strict limiting modulus comparison of U §4 applies as b→0 from either side. When h→0 any roots with phase→0 must approach zero by the same real level and phase equations there. Thus all remaining roots are separated uniformly from the limiting critical exponent, with the proper outer/inner sign. The small phase gap tends zero, so the local derivative sign and this compactness argument together give modulus ordering with gap at least c'e N^{-tau} for all roots (the bound is independent of phase offset). Taking the reference separating modulus to be the geometric mean of the two phase-zero endpoint moduli, the exchange factors in the subset formula obey

    |a_z|<=exp(-c N e N^{-tau}).

Here N e N^{-tau} >= N h N^{-2tau} >= N^{1/2-tau}; hence their entire absolute log-product contribution is o(1), even for all N factors. If a prefactor forces one factor, its modulus is at most one and all others obey the same bound.

The subcritical reference integral is exactly F_s(b)=0 (see U §2, b<0 calculation), and its quadrature error is now

    O(1 + e/[sqrt(h|b|)]) = O(1+N^tau).

We give the bound explicitly. The smooth derivative parts in U §5 still have uniformly bounded variation, and the grouped nonedge branch collision terms remain smooth because the relevant levels/poles are uniformly separated from the positive critical neighborhood. The inequality |u-u0|>=c sqrt(h|b|) on every near-critical root follows from Taylor |L-L0|<=C|u-u0|²/h when |u-u0|<=ch; outside that local disk it is immediate. The pole part derivative in u is O(e/|u-u0|²+e), hence integration of this derivative along the upper/lower arcs over dyadic annuli from radius sqrt(h|b|) up to the fixed critical neighborhood costs O(e/sqrt(h|b|)). The arc-length bound O(R) in a disk of radius R about u0 used in U §5 holds here too: the monotone radial parameter and second-derivative-at-angular-extremum sign are independent of the sign of b, and the omitted radial interval removes possible points rather than introducing additional angular extrema. For h bounded positive use the fixed small annulus near u0 as there; for h→0 the near-origin domain has the same sign test at angular extrema. Across phase zero each split arc joins its conjugate smoothly (derivative of Re J with respect to phase is zero at the positive real root since K is real). Thus the whole reference has phase derivative of variation bounded as stated; the centered-cell trapezoidal argument in U bounds the logarithmic error by that variation. Finally the positive critical prefactor denominator is >=c N sqrt(h|b|) and the remote collision prefactors are the same polynomial/integrable ones from U §6.

Consequently these large-excess sectors have log^+ Z=O(N^tau+log N), far smaller than the required power bound.

## 3. Large and very small h

If h>=N^{-1/2+tau} and e<=h N^{-tau}, use the original critical/positive contour. Error (1) is O(1+N^{1/2-tau}) since h<=1/2. On the unit exchange circle log absolute product <=sum exp(-ND). Near phase zero, the y^{3/2} loss gives at most C[1+N^{1/3}h^{-1/3}]<=C N^{1/2-tau/3}; the remaining Gaussian tail starting at c'h is negligible since h sqrt(N)>=N^tau. Root prefactors add O(log N). Together with §2 this proves the needed bound for all large h, including interior slopes where no arithmetic is needed.

If h<=N^{-1/2-tau}, there is a simpler argument: the exact stochastic trace W_m<=binom(N,m) gives log^+ W_m<= Nh log(eN/(Nh))=O(N^{1/2-tau}log N) when Nh>=1. At h=0 the trace has one state. No reference-root error is needed in this range.

## 4. Quantitative positive-level and ratio estimates in the intermediate range

Suppose N^{-1/2-tau}<=h<=N^{-1/2+tau}. By the reference bound (1) and e=O(h), its error is O(N^{1/4+tau/2}+1). We again use U's b>=0 choice. We first prove the quantitative bound

    b <= C delta/h <= C(h+sqrt(log N/N))       if b>0.

U §3 already shows b→0, u_x→0 for phase-zero meeting points at levels 0<=x<=b, and the exact relation
    delta theta_b = ∫_0^b epsilon Im K0(u_x) dx.
The phase equation gives Im u_x ≍ h theta_x uniformly for all x in this interval: indeed avg arg(1+C_i u_x) = Im u_x * avg_i∫_0^{C_i}|1+t u_x|^{-2}dt = h theta_x, with the average integral bounded above and below by fixed positive constants. Also epsilon Im K0(u_x)>=c Im u_x. It remains to see theta_{b/2}>=c theta_b, where angle increases monotonically with level. For sufficiently small angles, the phase-zero equation divided by theta uniquely solves |u|/u0 as an analytic even function of theta equal to 1 at theta=0, uniformly in small h: write Im log(1+C_i R e^{i theta})/theta=avg_i C_i R/(1+C_i R)+O(R theta²), scale R=u0 v and divide by h, then the v derivative is bounded below near v=1. This gives v=1+O(theta²), Im u≍h theta, Re u-u0=O(h theta²). The critical Taylor expansion therefore gives b(theta)≍ h theta² with fixed constants uniformly on that small interval (the main real quadratic term is positive, and errors can be made a small relative fraction by reducing the angle cutoff). If theta_b is in this interval, the desired angle comparison follows. Otherwise b/h is bounded below positively by monotonicity and its value at the fixed cutoff, so b/(2h) is too. The same local estimate bounds theta_{b/2} away from zero, and theta_b<=pi. Integrating over x∈[b/2,b] now proves delta>=c h b. Combine with §1.

Set eta=N^{-4tau}, M=N^{2tau}. Omit phases y<eta h and y>M h. The first group has O(N eta h+1)=O(N^{1/2-3tau}+1) factors; the second contributes O(N exp(-cN^{2tau})) via the global Gaussian loss. If e>h N^{-1/8}, then b=0 and the extra critical loss at y=eta h is >=c e sqrt(eta). It persists to the rest of the retained phases by the signed local phase derivative from U §3, since the largest retained phase M h→0 and all such roots tend to zero. Thus N D>=c N^{3/8-3tau} on the retained range and all its factors cost o(1).

Otherwise e/h<=N^{-1/8}; we need quantitative approximation of consecutive factor ratios by the endpoint rotation. On retained arcs y<=M h, b→0 and u→0 by U §4. The phase relation gives |Im u|<=C(h+y) using the same integral of the imaginary logarithm as above. In fact uniformly

    |u|<=C(h+y+b).

To see this, if |u|/max(h+y,b) were arbitrarily large, then Im u=o(|u|), hence Re u≈±|u|. The real level identity is
    av log|1+C_i u|=h log|u/u0|+av log(1+C_i u0)-b.
If Re u>0, the left side is >=c|u|, whereas the right side is <=h log(|u|/u0)+Ch=o(|u|), impossible. If Re u<0, the left side <=-c|u| whereas the right side >= -b (because |u|/u0 tends infinity), also impossible. The sequential contradiction gives a uniform constant. Thus |u|=O(N^{-1/2+3tau}) (absorb the logarithm in the deficit estimate by N^tau).

The distance to the critical point satisfies |u-u0|>=c h sqrt(eta): if within a fixed small multiple of h, Taylor gives |b+i phase|<=C |u-u0|²/h, and otherwise the bound is immediate. In the exact quotient K of U §3, U(u) is uniformly bounded away from zero, and K0(u)= -av(1/a_j)/av C_i+O(|u|+h). Hence on the retained range

    |K+v_i| <= C(|u|+h+(delta+e)/(h sqrt(eta)))
             <= C N^{-1/8+2tau}
             <= C N^{-1/9}.

The endpoint limits of the quotient are exactly v0,v1 as in U. Consecutive retained factors along each main half arc, whose phases differ by 2pi/N, therefore obey |a_{j+1}-zeta a_j|<=C N^{-1/9}, with zeta=exp(±2pi i v_i), by integrating dJ/dphase=iK; for the inverse or conjugate factors use the corresponding sign. This argument is uniform in the grid offset and works also when |a_j| is small (a_j are nonzero on these near-origin arcs; alternatively bound the difference directly by the exponential of the integrated quotient). Nonedge real-pole arc pieces have phases bounded away zero as h→0 and are outside this shrinking retained range.

## 5. Quantitative rotation cancellation

Fix either retained half arc and the sign of its unit-circle exchange multiplier omega. Put rho=N^{-5tau}, J=floor(N^{(5nu+10)tau}). Group its consecutive factors into complete blocks of J. Since |a_j|<=1 and |a_{j+1}-zeta a_j|<=C N^{-1/9}, within a block starting at a the j-th factor parameter differs from a zeta^j by at most C J N^{-1/9}, by telescoping the errors against a unit multiplier.

For any complex x of modulus <=1,
    log|1+x| <= log|1+(1-rho)x| - log(1-rho).
Indeed the squared ratio |1+r e^{i theta}|²/|1+(1-rho)r e^{i theta}|² increases in cos(theta) (differentiate, giving positive sign 2r rho [1-(1-rho)r²]); its maximum at theta=0 is at most (1-rho)^{-2}. The possible zero of 1+x is harmless. The regularized log is Lipschitz on the closed unit disk with constant <=1/rho, by the straight segment derivative bound. Thus replacing actual parameters by the ideal block rotation costs <=C J N^{-1/9}/rho per factor.

For the ideal block, the regularized circle log has absolutely convergent expansion
    log|1+(1-rho) omega a zeta^j|
       = Re∑_{k>=1}(-1)^{k+1} ((1-rho)omega a)^k zeta^{kj}/k.
The geometric sum of zeta^{kj} over J consecutive j has modulus <=2/|1-zeta^k|<=C k^nu using (DT). Hence the block average is <=C J^{-1}∑_{k>=1}(1-rho)^k k^{nu-1}<=C_nu J^{-1}rho^{-nu}. (Use exponential comparison and the gamma integral, or partition k into intervals of length rho^{-1}.)
Together with the regularization inequality, the block mean upper bound is
    C [rho + J^{-1}rho^{-nu} + J N^{-1/9}/rho] = O(N^{-5tau}).
For the last inequality J^{-1}rho^{-nu}=O(N^{-10tau}), and (5nu+20)tau<1/9 by the chosen conservative tau. This bound is uniform in all phase offsets, a and unit omega. There are at most O(N^{1/2+3tau}) retained factors in total across the fixed number of half arcs, so full-block log cost is O(N^{1/2-2tau}). The incomplete blocks, and at most one block excluded when a linear H_R prefactor forces one factor, cost O(J) because all remaining individual logs are bounded above by log2 and the forced factor has modulus <=1. J is a much smaller power than N^{1/2-2tau}. This proves the upper bound in the intermediate range after adding the reference estimate, omitted phase cost, and polynomial prefactors.

## 6. Sector uniformity and a new subsequential-selection class

The three h ranges exhaust every integer sector. Uniformity here means for any sequence with limit s interior or tending to an endpoint i satisfying (DT), a constant independent of m_N,k_N in the stated compact ranges gives the bound for all sufficiently large N. The ingredients requiring eventual closeness (e.g. b→0, t→t0 for interior) follow sequentially from U §1; a violation permits a compact convergent slope subsequence, then the corresponding estimates with the fixed local constants contradict it. Sectors with Z<1 are already trivial. Maximizing over k and summing up to N+1 terms gives W_m<= (N+1) max_k Z_{m,k}; the added log N is harmless.

For the opposite endpoint j with Liouville velocity, choose reduced approximants p/q with q→infty and |v_j-p/q|<=q^{-L}, for arbitrarily large fixed L exceeding (3/a+3)/2. Take N to be the nearest compatible integer above q^{3/a+1}. This is in the rational resonance window of L §4:
    N |qv_j-p| <= 2 sqrt(qN),
since N<=4/(q |v_j-p/q|²) eventually, and N/q³→infty. The explicit concatenated-lane lower bound gives some near-endpoint sector with log W>= c sqrt(N/q³) for large q. Relative to N^{1/2-a}, this is at least c N^a/q^{3/2}→infty by the choice of N. Every sector separated from endpoint j is bounded by C N^{1/2-a}, by compactness and §3/§5 for the finite-type competitor (for the fixed positive separation). Summing at most N+1 sectors leaves asymptotically all probability near endpoint j along this explicit sequence. The previous winding concentration and local frozen reduction therefore give pure endpoint local law (all-west for j=0, all-north for j=1).

The same consequence in fact applies to any competing velocity with sufficiently strong irrational approximation exponent, not necessarily Liouville: it is enough to have infinitely many reduced approximants satisfying |v_j-p/q|<=q^{-L} for one fixed L>(3/a+3)/2. The conservative exponent here is not intended sharp.

**Limitations.** This proof depends on the exact contour and general-product periodic arc/cancellation lemmas of U and the rational lane construction of L. The quantitative estimates, subcritical contour shift in §2, and finite-type cancellation are the new written work to review. It neither claims exact endpoint pressures nor classifies the full cluster sets (including general both-irrational or both-rational asymmetric arrays). No source question is reclassified complete, nor is a principal Lean or literature-priority claim made.
