# K147: sharp two-fixed-boundary partition exponent for all centered non-Gaussian stable tandem domains

**Independently reviewed full theorem for the stated partition asymptotic scope.** Assume the critical centered tandem probabilities p,q_r of K147, and that the vertical marginal Y is in a strictly alpha-stable domain of attraction with 1<alpha<2, norm b_N chosen so N P(Y>b_N)→1. No pointwise regular variation of q_r needed. For fixed original KMSW boundary start x=(0,b) and end y=(c,0), on compatible lengths 2N=b+c (mod g), g=gcd{r+2:q_r>0}, prove
    P_N^+(x,y) ~ g h(0,b)h(0,c) C_alpha/(N² b_N^4),     C_alpha>0,
where h(0,k)=(k+1)(k+2)/(2p) and explicit C_alpha given below. The original weighted partition function multiplies by lambda^(b+c) C(lambda)^N. This settles the sharp finite-size partition asymptotic and existence of eventual admissible sizes in the entire critical stable attraction range, including arbitrary irregular q_r within that range. It does NOT by itself give the conditioned stable contour path limit, nor the noncritical/irregular no-attraction classes.

The exact combinatorial starting expression is Bousquet-Melou–Fusy–Raschel (BFR) arXiv:1905.04256, Theorem 3.2 and Corollary 3.3 equation (13), explicitly credited. The two integration-by-parts simplifications below remove all high-order cancellations; second-difference scaling and strict positivity are then derived.

## 1. Exact fixed-boundary formula from the divided difference

Change step variables A=1/x, B=y. The probability step generating function is
    S(A,B)=p/(A B)+sum_(r>=0) q_r sum_(i=0)^r A^i B^(r-i)
          = [G(A)-G(B)]/(A-B),
    G(z)=sum_r q_r z^(r+1)-p/z.
It is symmetric in A,B. Use BFR equation (13), with their time replaced by p t and face weights q_r/p (their SE weight1). For start (0,b) obtain the following coefficient formula for end (c,0), c≥0:
    P_N^+ = -(1/p) sum_(j=0)^b CT A^(c+b-j+1) B^(j+2) S_B(A,B)
        [ (1+sum_r(r+1)q_r A^(r+2)/p) S^N - A² S^(N+1)/p ].
Here CT extracts constant term in A,B, and S_B is derivative with respect to B. For N≥0 (including extracting the 1/t term via N+1), integration by parts uses
    CT B^(j+2) S_B S^N = -(j+1)/(N+1) CT B^(j+1)S^(N+1).
Apply the same to the N+1 term. The bracket then becomes, at common factor 1/(p(N+1)),
    A² [S(A,A)-S(A,B)+S(A,B)/(N+2)] S^(N+1).
Indeed S(A,A)=p/A²+sum_r(r+1)q_r A^r. Since S is a divided difference,
    S(A,A)-S(A,B)=(A-B) S_A(A,B).
Consequently
    [S(A,A)-S+S/(N+2)] S^(N+1)
      = (1/(N+2)) partial_A[(A-B) S^(N+2)].
Integrate by parts in A, with CT A^k partial_A H = -(k-1) CT A^(k-1)H. This gives the exact identity, with k_j=c+b-j+2 and l_j=j+1:
    P_N^+ = 1/[p²(N+1)(N+2)] sum_(j=0)^b l_j k_j
      CT [A^k_j B^(l_j+1) - A^(k_j+1) B^l_j] S(A,B)^(N+2).    (∗)

No boundary correction survives these differentiations. For infinite q, prove first finite support then fix N,b,c and truncate widths: both original killed coefficient and the free CT expression have total face width determined by total number of edge steps and fixed displacement, hence all sufficiently large widths cannot contribute at fixed N. Thus (∗) holds for all nonnegative weights, including unbounded support. No assumption of finite higher moments for (∗). An exact small-instance independent DP check is included in companion script.

## 2. Joint stable law and Fourier domination

Let Y vertical step: P(Y=-1)=p, P(Y=j)=d_j=sum_(r>=j) q_r. The centered stable domain condition gives P(Y>x) regularly varying exponent -alpha (spectrally positive, since negative increments bounded). By monotone density theorem d_j~alpha P(Y>j)/j. The total face width R has tail
    P(R>j) = sum_(r>j)(r+1)q_r
            = (j+2)d_(j+1)+sum_(r>=j+2)d_r
            ~ (alpha+1) P(Y>j).
Assign R=0 for the southeast step in this tail statement; irrelevant at positive threshold. Conditional on R=r for a face, split i uniform 0,...,r. Thus normalized b_N gives bivariate strictly alpha-stable limit of transformed steps T=(-X,Y), with Lévy measure
    nu(dr,dt)=alpha(alpha+1) r^(-1-alpha) dr dt,  r>0, 0<t<1,
    jump (r t,r(1-t)).
The unit southwest step is bounded and its drift balances the mean. This assertion follows directly from vague convergence of the rescaled jump measures: for test functions compactly supported away from zero, use the RV radial tail and Riemann sums over the uniform marks; small-jump quadratic tails tend zero uniformly on shrinking cutoffs by Karamata, large first-tail terms bounded by shrinking power for growing cutoff. Centering then yields the joint characteristic limit
    S(e^(iu/b_N), e^(iv/b_N))^N → exp(∫ [exp(i r(tu+(1-t)v))-1-i r(tu+(1-t)v)] nu(dr,dt)) =: Phi_alpha(u,v).
The radial tail and uniform marks give, uniformly in directions theta on unit circle,
    1-Re S(e^(i s theta_1),e^(i s theta_2)) comparable to P(R>1/s) as s↓0.
For a detailed uniform bound: the directional integral of (1-cos(r(t theta_1+(1-t)theta_2))) against nu over fixed radial [1,2] is continuous and strictly positive for every unit theta (since affine t theta_1+(1-t)theta_2 cannot vanish identically); by compactness positive minimum. Upper bound via small/large tails as above. Imaginary part, using centering and the same second-truncated and tail-first bounds, is O(P(R>1/s)), so |S|≤exp(-C P(R>1/s)). Potter yields on scaled neighborhoods |(u,v)|≥1 an integrable exp(-C |(u,v)|^(alpha-eta)) domination, also after multiplying any fixed polynomial. Away from modulus-one frequencies on the torus, exponential domination uniform. This proves uniform Fourier LLT and justifies the differentiated integrals below.

The transformed step difference lattice contains (1,-1) and its sum-coordinate image is gZ, g=gcd{r+2:q_r>0}. Thus annihilator consists of g points with angles A,B equal mod 2pi, angle 2pi j/g. Each monomial in (∗) has total degree k_j+l_j+1=b+c+4. Since each transformed step has coordinate sum -2 mod g, S^(N+2) phases precisely match when 2N≡b+c mod g. In compatible class all neighborhoods contribute the same integral, giving factor g; incompatible coefficients zero.

## 3. Second differences, polynomial coefficient and asymptotic

For each j, symmetrize the monomial bracket in (∗) using the symmetry of S. Put k=k_j,l=l_j, u,v the scaled Fourier coordinates. The symmetrized bracket is exactly
    exp(i(k+l+1)(u+v)/(2b_N)) [
        cos((k-l-1)(u-v)/(2b_N)) - cos((k-l+1)(u-v)/(2b_N)) ].
Multiply by b_N²: the pointwise limit is (k-l)(u-v)²/2, and the absolute bound is C_(b,c)(u-v)² by the cosine inequality |cos s-1|<=s²/2. The extra 2 time steps in S^(N+2) do not affect limiting Phi. Fourier domination from §2 hence gives
    b_N^4/g * CT [A^k B^(l+1)-A^(k+1)B^l] S^(N+2)
      → (k-l) C_alpha/2,
    C_alpha=(2pi)^(-2) integral_R² (u-v)² Phi_alpha(u,v) du dv.
This integral is real by conjugation under (u,v)→(-u,-v), finite by exponential domination. Inserting into (∗) gives polynomial factor
    (1/2)sum_(j=0)^b (j+1)(c+b-j+2)(c+b-2j+1)
      = [(b+1)(b+2)(c+1)(c+2)]/4.
Verified by summing powers of j or expanding elementary polynomials; companion script checks exactly. Dividing by p² equals h(0,b)h(0,c). Thus limit constant as asserted, provided strictly positive, which is verified next. As a normalization cross-check, for Gaussian covariance [[2,1],[1,2]] of transformed T with variance 2 each, the same differentiated integral equals 1/(pi sqrt(3)), precisely the reviewed Gaussian result (replace covariance by gamma M if b_N=sqrt N).

## 4. Strict positivity without assuming a mode for the one-sided stable law

Write limiting stable process at time1 in coordinates U=T_1+T_2 and V=T_1-T_2. Jump (R,R M) with M uniform [-1,1], independent over radii. For U use compensated radial Poisson jumps, for V compensation zero. Radii have Levy intensity constant r^(-1-alpha) dr. Conditional on the multiset of radial jumps, U deterministic, V is a sum of independent centered uniforms with widths r. Small jumps converge conditionally a.s. since sum r_i² finite near zero; there are finitely many above every positive threshold and almost surely at least one positive largest width. Conditional V density g exists (convolve the largest uniform with all others), symmetric unimodal since convolution preserves symmetric unimodality and weak limits preserve it. Thus g(0)-g(v)≥0 for all v (take continuous version using at least two uniforms).

We now show that a positive contribution has curvature bounded strictly away from zero at U=0. Fix a small threshold epsilon>0. Large jumps >epsilon have finite Poisson count; subtract deterministic drift
    d_epsilon=integral_(epsilon,infty) r nu(dr)=C epsilon^(1-alpha)/(alpha-1),
and put R=d_epsilon/3. As epsilon→0, R→∞, while E sum_(r_i<=epsilon) r_i²=C epsilon^(2-alpha)/(2-alpha)→0. The small compensated U_s has mean0 and variance equal this expectation. The event E_s of |U_s|<R/100 and sum small squared radii <R²/10^4 has strictly positive (indeed near1 for small epsilon) probability by Chebyshev and Markov.

Independently require exactly three large jumps, all widths in [0.9R,1.1R]. For given small radii in E_s, restrict first two widths to [0.995R,1.005R]; the third can vary through an interval of length 2delta centered at d_epsilon-U_s-r_1-r_2 in [0.98R,1.02R] whenever delta<R/100. The independent Poisson configuration probability, including no other large jumps, is bounded below by C_epsilon delta uniformly on E_s, since radial intensities positive continuous on these compact intervals (labeling the three iid radii given count or use disjoint label intervals; either yields positive constant). Hence the event E=these conditions and |U|<=delta has probability >=C_delta0 delta, with constant independent of delta→0.

For triple widths r_1,r_2,r_3 in [0.9R,1.1R], let g_3 be density of three independent uniform [-r_i,r_i]. The elementary convolution formula is
    g_3(v)=1/(16 r_1 r_2 r_3) sum_(J subset{1,2,3})(-1)^|J| (v+sum_i r_i-2 sum_(i∈J)r_i)_+².
Thus g_3 is C¹ with Lipschitz derivative; its a.e. second derivative equals -1/(4 r_1 r_2 r_3) on |v|<0.5R (only empty and three singleton terms contribute), and is bounded in absolute value by 1/(r_1 r_2 r_3) everywhere. For the small-jump V_s given radii in E_s, mean0 variance =sum small r_i²/3<R²/(3*10^4). For |v|<0.1R, Chebyshev P(|V_s|≥0.4R)≤1/(3*10^4*0.16)<0.001. Convolve g_3 with this conditional small-jump law. The second (distributional, a.e.) derivative on |v|<0.1R is <= -c/R³, uniformly on the good configurations; bounded g_3'' allows integration and the density is symmetric. Therefore g_cond(0)-g_cond(v)>=c v²/R³ there, for either sign of v. All other radius configurations contribute nonnegatively.

Let f_{U,V}(u,v) denote the continuously differentiable to all orders stable density, whose existence and bounded smooth derivatives follow from exponential characteristic domination. For small v and any delta<R/100, integrate f_{U,V}(u,0)-f_{U,V}(u,v) in |u|<=delta. The conditional density disintegration gives a quantity at least c_epsilon delta v²/R³. To justify evaluations at fixed v even if the conditional density version is only a.e.: first integrate v over small intervals and approximate, using individual conditional continuity and unimodality to dominate near 0 by g_cond(0); its expectation on the U strip equals the continuous marginal-in-U density at V=0 by monotone convergence of symmetric-average densities on shrinking intervals. This expectation is finite since joint density bounded. Dominated convergence yields conditional identity at v=0 and any v. Divide by 2delta and send delta→0 using joint continuity: f_{U,V}(0,0)-f_{U,V}(0,v)>=c' v² for all sufficiently small v. Consequently f_{U,V,vv}(0,0)<0. The density f_T(t1,t2)=2 f_{U,V}(t1+t2,t1-t2), so (partial_t1-partial_t2)^2 f_T(0,0)=8 f_{U,V,vv}(0,0)<0. By Fourier inversion this negative derivative is exactly -C_alpha. Thus C_alpha>0.

The same proof is robust to changing b_N by a fixed constant (changes Levy intensity and f). In particular this positivity does not presume the spectrally positive marginal stable density is maximized at U=0; we prove strict curvature only along the symmetric transverse coordinate at U=0.

## Conclusion and limits

Every critical stable-domain finite boundary partition now has sharp power law N^(-2) b_N^(-4), including all alpha∈(1,2) and all arbitrary nonnegative weight sequences in that domain. Exact width support gcd is respected; since C_alpha>0, every sufficiently large compatible length is admissible. BFR receives credit for the starting identities, classical stable attraction and LLT tools for the free law. Need further work for the two-ended stable contour limit, nonstable irregular domains and noncritical drift. Thus still partial original K147, no discovery priority or complete Lean claim. Independent internal review passed at the stated scope.
