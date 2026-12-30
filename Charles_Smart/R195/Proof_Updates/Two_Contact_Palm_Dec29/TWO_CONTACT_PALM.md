# R195 two-contact Palm law and adjacent-corner cap bound
December 29, 2026. Exact written structural result, not a decision of 3/4.

## Periodic rotation disintegration
Use the periodic model and notation of the R195 manuscript, with period L, stationary old convex polygon f satisfying f(x+L)=f(x)+Lx+L²/2 and fresh marks on the vertical residual coordinate η≥0, unit intensity on a fundamental interval times [0,∞). For any line P(z)=sz+b define its residual cap on mark orbits by
 C_P(ξ)=max_{k∈Z} (P(ξ+kL)-f(ξ+kL))_+,
 A_P=∫_period C_P(ξ)dξ.
The maximizer may be taken at the copy ξ+kL nearest slope s; the two-copy tie is immaterial to area. The void event below P is precisely absence of marks in 0≤η<C_P(ξ). This identifies the same A as the existing cap model.

Condition on an inserted distinct-orbit edge with contacts x<y in the nearest-copy interval I_s, at heights P(x),P(y), and on the old f. Its void condition is that all remaining marks are absent below C_P. The unrestricted Poisson cloud above C_P remains independent. Put P_-(z)=P(z)-r(z-x), P_+(z)=P(z)+t(z-y), r,t≥0. Let J_- and J_+ denote the adjacent slope jumps at x and y in the new polygon. The event J_-≥r and J_+≥t is exactly that these two pivot lines support at the original contacts. Its conditional probability is
 S(r,t)=χ(r,t) exp(-∫_period[max(C_P,C_{P_-},C_{P_+})-C_P]dξ),
where χ is the indicator that no periodic copy of either inserted contact lies strictly below either pivot line. All slopes for which the original edge is legal are accounted for; using χ avoids silently ignoring periodic copies. This follows directly since the union of forbidden residual mark sets has height max(C_P,C_{P_-},C_{P_+}), with the original void C_P already imposed. At the null ties one may take weak inequalities.

In the ordinary nonperiodic model the two added regions lie on disjoint horizontal portions z<x and z>y, and the inserted contacts themselves satisfy the pivots, so the two waiting times are conditionally independent, with
 S_-(r)=exp(-∫_{z<x}[P(z)+r(x-z)-max(P(z),f(z))]_+ dz),
 S_+(t)=exp(-∫_{z>y}[P(z)+t(z-y)-max(P(z),f(z))]_+ dz).
The periodic formula is exact without invoking existence of an infinite stationary law. When both rotated cap extensions fit within disjoint nonoverlapping orbit representatives and the two original marked orbits remain legal, these nonperiodic factorized formulas also apply locally.

## Mecke-Palm disintegration
For every nonnegative measurable Φ(e,j,k) of an edge's length and adjacent jumps, the two-point insertion formula with the Jacobian y-x gives
 (1/L) E Σ_distinct-edge Φ(e,J_-,J_+)
 = E_{s,A} [(ℓ²/6) E_{X,Y} E_{J_-,J_+|f,s,A,X,Y} Φ(ℓ(Y-X),J_-,J_+)],
where s uniform on a period, A~Exp(1), ℓ=b_cap-a_cap, and X,Y have joint density 6(Y-X) on 0<X<Y<1, independent of the cap coordinates given (f,s,A). The inserted positions are a_cap+ℓX, a_cap+ℓY. They use the survival law above. Indeed the integral over x<y of y-x is ℓ³/6; changing line intercept to area has db=dA/ℓ, yielding ℓ²/6. This formula accommodates both unclipped and clipped caps. Conditional on a distinct edge chosen via this weighting, fractional edge length D=Y-X has density 6d(1-d), i.e. Beta(2,2). It is independent of ℓ under the edge-biased sampling. A same-orbit edge appears only for N=1, has length L and adjacent jumps L.
 
In particular, let (J,e,K) describe the old vertex containing a uniform slope, its outgoing edge length, and the slope jump at the far endpoint of that edge. The uniform slope law is the J-biasing of the old outgoing-edge Palm law: summation over edge vertices weights each by J/L. By centered stationarity it equals that law for the new polygon. Thus for any nonnegative test Ψ of the triples,
 E_{stationary,slope} Ψ(J,e,K)
 = P(N=1) Ψ(L,L,L)
 + E_{f,s,A}[(ℓ²/6) E_{X,Y} E[J_- Ψ(J_-,ℓ(Y-X),J_+)]],
with the same conditional waiting-time law above. The normalization identity at Ψ=1 reproduces E_s 1=1, not a new drift bound. This exact joint transform retains the dependence of outgoing-edge length and the adjacent two angular jumps, rather than using only the marginal inverse jump.

## Stronger adjacent-corner cap comparison
For an old supporting vertex at coordinate zero, take its slope interval of width J>0 and a uniform slope within it, giving z=UJ and u=(1-U)J (U uniform on (0,1), independent of the slope-biased vertex triple). Let e be the outgoing edge length and K the next slope jump. Subtract the selected supporting affine function; convexity of the old polygon gives the three-segment lower profile
 f_rel(x)≥z(-x) for x≤0,
 f_rel(x)=u x for 0≤x≤e,
 f_rel(x)≥u x+K(x-e) for x≥e.
Write t for the cap intercept rise, and [a,b] its horizontal interval in the nearest-copy domain. The left length m=-a and right length n=b obey m,n≥0, m+n=ℓ. Since the central cap height is t and the two endpoint heights are nonnegative, concavity gives A≥tℓ/2, including both-clipped caps. Moreover z m≤t and u n+K(n-e)_+≤t. Therefore
 ℓ ≤ 2A/(zℓ)+min(2A/(uℓ),(2A/ℓ+Ke)/(u+K)).
Equivalently,
 ℓ²≤2A(1/z+1/u),
 ℓ² - [Ke/(u+K)]ℓ ≤ 2A(1/z+1/(u+K)).
The second constraint uses the genuine next curvature corner, not merely the central wedge. For K>0 it strictly improves the first whenever the uncorrected wedge right length at area A exceeds e. The same result with left-neighbor data follows by reflection. Consequently the cap width is bounded above by the minimum of the original wedge upper bound and the positive root of the displayed improved quadratic.

Taking the reciprocal and averaging over independent A~Exp(1), U~Unif(0,1) and stationary slope-biased triples yields a new lower comparison for v_L. By the exact preceding Mecke-Palm formula the latter average admits a two-generation conditional representation in terms of cap geometry and the explicit joint rotation-void law. This is an exact structural route to a tighter comparison: no arbitrary independence between adjacent slopes and edge lengths, no hypothetical invariant curvature law, no assumption of infinite stationary shape.

## Controlled exploratory calculation, not a proof of the sign
sim_period.cpp simulates the finite periodic process by fresh Poisson marks up to a deterministic upper cutoff from the first orbit's repeated chords, then centers every hull. Exploratory runs (seed 41, 100,000 updates each after burn-in, 2,000-step batch SE) gave:
 L=4: 0.75202819 (SE .00088090)
 L=6: 0.75384951 (SE .00075868)
 L=10: 0.75371833 (SE .00065582)
 L=16: 0.75422692 (SE .00052250)
These are floating-point statistical observations only. No explicit finite-L extrapolation bound or deterministic error certifies the comparison to 3/4. The new transform is not evaluated tightly enough to exclude 3/4, so Q28 remains partial and the previous certified enclosure remains unchanged.

## Exact area correction from every interior neighboring corner
The preceding cap-width quadratic can be strengthened further without any additional stochastic assumptions. For an unclipped cap let the selected old vertex be at 0 and the endpoints be -m,n, with height t at 0 and cap height zero at the two endpoints. Decompose H=P-f separately on [-m,0] and [0,n] as the linear interpolation of the endpoint values plus the Green-function tents of the negative distributional second derivative, which is exactly the old curvature measure κ. The integral of the tent of unit curvature mass at q in an interval [a,b] is (q-a)(b-q)/2: its apex height is (q-a)(b-q)/(b-a), and its area is half width times height. Thus exactly
 A = t(m+n)/2 + 1/2 ∫_{(-m,0)} (q+m)(-q)dκ(q)
                    + 1/2 ∫_{(0,n)} q(n-q)dκ(q).
For clipped caps with endpoint cap heights H(-m),H(n)≥0 the right-hand side has the additional nonnegative terms m H(-m)/2+n H(n)/2. The central kink at zero is excluded because the two pieces already share the true height t there.

If the next right corner is at e with jump K, we get A≥tℓ/2+Ke(n-e)_+/2. In addition t≥max(z m,u n+K(n-e)_+). Thus the one-dimensional deterministic optimization
 2A ≥ ℓ max(z(ℓ-n), u n+K(n-e)_+) + Ke(n-e)_+,  0≤n≤ℓ
is sharper than the two quadratics above. It is piecewise linear in n for fixed ℓ, so its minimum is attained at a piece boundary or where the two arguments of max coincide (including n=0,ℓ,e when legal). For each fixed (J,e,K,U,A), the largest ℓ allowed by this inequality can be found by rational inequalities and at most quadratic roots. Adding the left-neighbor corner or further known corners adds independent positive Green-tent terms, without assuming any independence of curvature marks.

For completeness the last one-corner optimization has an explicit strict bound. Put J=z+u and U=z/J. If the original wedge width W=sqrt(2AJ/(zu)) is at most e/U, no correction is needed. Otherwise, for ℓ>e/U the minimizing n lies at e or at n_*=(zℓ+Ke)/(J+K): in the piece e≤n≤n_* its objective derivative is Ke-zℓ, and in n≥n_* its derivative is positive. At n=e the value is zℓ(ℓ-e), while at n_* the value simplifies exactly to
 [z(u+K)ℓ²-KJ e²]/(J+K).
Hence
 ℓ≤min(W, max(e/U, (e+sqrt(e²+8A/z))/2,
                      sqrt((2A(J+K)+KJ e²)/(z(u+K))))).
When W>e/U and K>0, each of the three inner alternatives is strictly smaller than W: substituting W in the first objective exceeds 2A by z W(UW-e), and in the second by KJ((UW)²-e²)/(J+K). Thus this bound strictly improves the original wedge for every such cap query, with no unknown choice of convex polygon geometry.

A usable conditional stochastic lower law for the ordinary nonperiodic adjacent gaps also follows. At the old cap's left boundary a, let z0=s-f'(a-) > 0, and let the new left edge contact be x≥a, distance d=x-a. Rotating down about x by r<z0 sweeps the inside triangle of area r d²/2 plus an exterior region bounded above by the triangle with height r d and width r d/(z0-r), by convexity of f outside a. Hence
 P(J_-≥r | edge cap and contacts) ≥ exp[-r d² z0/(2(z0-r))].
With E~Exp(1), this means J_- stochastically dominates z0 E/(E+z0 d²/2). Similarly J_+ dominates u0 E'/(E'+u0 d_+²/2), u0=f'(b+)-s, d_+=b-y. The two lower variables can be sampled independently conditional on f and the cap/contacts by the exact nonperiodic factorization. Periodic clipping requires checking the two swept regions and inserted copies explicitly, rather than asserting global conditional independence. This lower comparison, together with the exact edge Palm weighting and the improved cap-width expression, supplies a possible analytic route to a numerical certificate; no successful .75 crossing currently follows.
