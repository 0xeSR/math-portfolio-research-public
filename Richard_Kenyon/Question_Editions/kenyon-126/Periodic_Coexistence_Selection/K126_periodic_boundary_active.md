# K126 — complete random/deterministic classification of periodic free-endpoint boxes when c>R(a,b)

This supplement uses all definitions and the exact microscopic factorization, PF axis laws and Bernoulli strict-chain construction of K126_periodic_inactive_wall.md. Primary source: Kenyon–Prause, *The genus-zero five-vertex model*, arXiv:2101.04195v3, §5 Question 1, asks whether the actual limiting configuration remains random in the coexistence region (boxed plane partitions are their example). We extend the prior inactive-cap theorem to the entire boundary-active regime c>R(a,b), including c=G(a,b)>R(a,b). We do not classify residual profiles when c≤R(a,b). No full principal-theorem Lean or literature-priority claim is made.

## Theorem

Fix positive periodic lists α,β with r_{x,y}=α_xβ_y<1 and a common period P, the exact free-endpoint A_n×B_n×M_n boxed ensemble defined previously, and limiting positive aspect ratios a,b,c. Work along any fixed pair of terminal residues A_n,B_n modulo P. Let U_x,U_y be the respective unbounded axis PF speeds, R the bulk passage shape, and G the previous free residual shape. Assume c>R(a,b). Then:
* If c>G(a,b), the prior uniform random shift theorem applies.
* If R(a,b)<c≤G(a,b), the full rescaled physical height converges uniformly in probability to a deterministic surface. Its residual array shape in the open quadrant is given explicitly below, via two scalar convex-obstacle profiles. The global shift vanishes macroscopically.

In particular, for each system of periodic weights and fixed box residues, the threshold between random and deterministic full surfaces is exactly G(a,b) throughout the region c>R(a,b). The two thresholds and axis profiles can be calculated using finite transfer matrices and the one-dimensional variational formula in §1.

## 1. Explicit periodic bulk shape

Let A_i=α_i² and B_j=β_j² (these uppercase symbols in this section denote squared weight lists, not box dimensions). On a finite physical rectangle, prescribe independent bottom horizontal height increments with Bernoulli odds zA_i and left vertical height increments with Bernoulli odds B_j/z, z>0. The internal directed update is exactly that of Bernoulli strict-chain height:

    H(i,j)=max(H(i−1,j),H(i,j−1),H(i−1,j−1)+Bernoulli(A_i B_j)).

If the two incoming increments are 00, the two outgoing are 11 with probability p=A_iB_j or 00 otherwise; 11 maps to 00, and unequal increments are unchanged. The two-bit product law of the stated odds is reversible for this gate (weight of 11 relative to 00 is precisely p). Sweeping a frontier therefore preserves independence and the correct odds of every cut label. This is the same finite product-cut argument independently reviewed in K148. In particular sums on a row or column consist of independent Bernoulli increments, with periodic means. The scaled height from stationary inputs tends uniformly in probability to

    S(z)x+T(z)y,
    S(z)=av_i z A_i/(1+z A_i),   T(z)=av_j B_j/(z+B_j).

Chernoff and a finite mesh or a union bound give uniformity. The independent interior Bernoulli field remains the ordinary D strict-chain field, independent of the axis inputs. The exact last-passage exit decomposition, justified by the same D recursion, now gives in the limit

    Sx+Ty = max{ max_{0≤u≤x}(Su+d(x−u,y)),
                 max_{0≤v≤y}(Tv+d(x,y−v)) }.

In particular d(x,y)≤inf_z(Sx+Ty). To prove equality, suppose x,y>0 lie in the characteristic cone with a finite z such that x/y=−T'(z)/S'(z). A positive horizontal exit u contributes strictly less than Sx+Ty: the function in the infimum evaluated at (x−u,y) has derivative −S'(z)u<0 at z, so a slightly higher parameter reduces it. For a positive vertical exit the derivative is −T'(z)v>0, so a slightly lower parameter reduces it. Thus if d(x,y)<Sx+Ty, even the zero exits are strictly deficient. Compactness of the exit intervals and continuity then contradict the displayed exact identity. The ratio −T'/S' is strictly decreasing: differentiate the ratio of their positive term sums; each pair's numerator/denominator ratio is a positive constant times ((1+zA_i)/(z+B_j))², whose derivative is negative since A_iB_j<1. The finite-z characteristic cone therefore covers the intermediate direction ratios. At its endpoint directions equality follows by continuity. For directions beyond either endpoint, the envelope is the saturated value x or y, and monotonicity of d extends that boundary equality to the entire saturated cone, using d≤min(x,y). The axes follow by continuity.

Consequently the bulk Bernoulli and inverse shapes are

    d(x,y)=inf_{z∈[0,∞]} { S(z)x+T(z)y },
    R(x,y)=inf_{z>0} [ S(z)x+T(z)y ]/[1−S(z)−T(z)].

The second formula follows from the first by substituting (x+h,y+h) into d≥h; the denominator is positive at finite z because each individual pair of Bernoulli means sums to less than one. This is a concrete one-dimensional rational optimization with endpoint limits. It also shows the threshold function is concave and homogeneous; equivalently its hypograph is {h≥0:d(x+h,y+h)≥h}, convex by concavity of d. All the probabilistic bulk shape estimates of the inactive-wall proof remain valid. This stationary-shape derivation uses the standard stationary last-passage technique and does not itself claim priority. The continuum lane independently reviewed the product-cut invariance, strict characteristic envelope argument, endpoint saturation, and inverse R formula and found no flaw.

## 2. Strong lower-tail bound for periodic strict-chain bulk passage

We need a lower-tail bound of order exp(−κn²), rather than the bounded-difference exp(−κn) upper bound previously proved. For a fixed positive scaled rectangle (x,y) and tolerance ε>0, use the directional LLN to choose large fixed period-aligned block dimensions u,v with aspect ratio sufficiently close to x:y and with mean block D sufficiently close to their scaled d. Partition the macroscopic rectangle into this u×v coarse grid. By choosing the ratio error and reserved transverse margin small enough, a chain of m=Θ(n) successive coarse diagonal blocks fits, with sum of block means at least n(d(x,y)−ε/2). There are Θ(n) such parallel coarse diagonals of length m: shift the initial coarse column (or row) by each of the allowed margin offsets. All their blocks are disjoint. Each chain concatenates successful strict chains in its successive blocks, producing a valid strict chain in the whole rectangle. The random optimal block chain counts are independent, bounded, and (by period alignment) identically distributed at the relevant phase. Hoeffding bounds the event that one such concatenated chain has weight below n(d−ε) by exp(−κ n). Since the Θ(n) chains use pairwise disjoint independent Bernoulli sets, the event D<n(d−ε), which forces every such concatenated chain below threshold, is at most exp(−κ' n²).

For precision, choose a rational positive direction (x',y') just inside (x,y) and close enough that d differs by <ε/8. Choose a fixed large period-aligned block along that rational direction with E D divided by its scale >d(x',y')−ε/8. Use the number of diagonal blocks corresponding to n times that direction, reduced by a sufficiently small additional relative margin if necessary. The strict dimension slack permits a positive multiple of n distinct parallel coarse offsets; discarding the margin changes total expected passage by <ε/4. This gives the displayed constants and avoids rounding or aspect-ratio issues. Uniform versions for widths/heights in a compact positive rectangle follow by a finite mesh of smaller contained target rectangles, monotonicity and the coordinate Lipschitz bound for d; the finitely many phases have positive uniform constants. Union over the polynomially many bounded-window starts and target rectangles preserves the speed-n² estimate.

For the inverse single-source bulk height, identity in the previous proof and the strict crossing at R for positive widths and heights imply uniform lower failure probability exp(−κ n²) for relative passage <n(R−ε) on compact positive target rectangles, after polynomial union over all translated sources in a bounded physical window. When R−ε≤0 the bound is trivial. Otherwise the d crossing gives a fixed positive margin by compactness. Upper failure exp(−κ n) for all bounded sizes, including degenerate directions, was already established.

## 3. Conditional bulk estimates under the cap

For each origin residue J0, the unbounded representative samples its two independent axes and its independent physical Bernoulli field, then reweights by orbit multiplicity N(L,J0) to impose the box. Given deterministic axis arrays, the first-failure maps and their compositions are increasing in physical Bernoulli successes; therefore L(A,B) is increasing and N is decreasing. The event that any of the relevant bulk upper estimates D≤d+ε fails is increasing. Harris's inequality for the product Bernoulli field gives, conditional on any axes,

    E[1_upper_failure N | axes] ≤ P(upper_failure | axes) E[N | axes].

The same uniform upper event can be used over every possible start/endpoint in a bounded window, since whenever N>0 all axis heights are at most M. N may be determined by truncating the first-failure queries at the cap, so finite Harris suffices; equivalently take finite approximations in the countable product. Thus the upper bulk LLN estimate remains true with its exponential probability bound under the cap, however rare the cap itself is.

If c>R(a,b), choose small positive target slopes on both axes, so their cumulative heights plus the bulk R exit maxima at (a,b) are below c by a fixed margin. Both axes can realize these uniformly at a cost at most exp(O(n)) in inverse probability, by the finite-block exponential tilt described below. The upper bulk LLN gives them an asymptotically certain set of compatible bulk completions, with N≥κn. Hence the normalizing expectation E N under each unbounded representative is at least exp(−C n). The speed-n² lower-bulk failure probability from §2, even after weighting by N≤O(n) and dividing by this denominator, still vanishes exponentially. This proves both conditional bulk estimates for all c>R(a,b), independently of whether the axes are active.

## 4. Axis path large deviations by finite PF blocks

For the horizontal axis use its tilted finite positive period matrices from the previous proof, and let

    Λ(θ)=(log ρ_x(θ)−log ρ_x(0))/P,
    θ_+=−log(γ)/P>0,
    I(v)=sup_{θ<θ_+} [θv−Λ(θ)].

Its domain of finite pressure is (−∞,θ_+). For each entry, summing the full-period quotient of an increment yields the common factor (1−γe^{θP})^−1, times a positive residue-dependent exponential coefficient. Thus the pressure is −log(1−γe^{θP}) plus a convex analytic residue pressure and constants. The latter convexity follows by Hölder on finite matrix product partition functions and passing to the PF limit. The geometric denominator has strictly positive second derivative, hence Λ is strictly convex and analytic. Its derivative ranges continuously from 0 at θ→−∞ to ∞ at θ↑θ_+ (for the former, the zero-increment diagonal gives a positive finite lower bound on untilted-normalized pressure and all positive-θ-direction increments are nonnegative; for the latter the geometric pole diverges with unbounded derivative, while the residue pressure stays analytic). Therefore I is strictly convex on v>0 with derivative I'(v) equal to the inverse of Λ', and unique minimum zero at U_x. It extends lower semicontinuously to v=0, with I(0) finite; strict convexity up to zero follows by integrating the strictly increasing derivative on positive values.

Represent a scaled axis by its nonnegative increment measure μ_n=(1/n)Σ_i t_i δ_{z_i}, on [0,a], where t_i are successive increments and z_i uses the rescaled cell positions (rescaling the final index to exactly a changes all positions o(1)). For any continuous test θ:[0,a]→(−∞,θ_+), the limiting exponential moment is

    lim (1/n)log E exp(n∫θ dμ_n)=∫_0^a Λ(θ(z)) dz.

For step-constant θ this follows by multiplying the corresponding tilted finite positive matrices over each macroscopic block, grouping full periods and comparing vectors componentwise to positive PF eigenvectors at the finitely many block tilts. The multiplicative comparisons are independent of n, initial residue and terminal state. Dividing by the original product normalization gives the stated sum of block pressures. For continuous θ sandwich by step functions uniformly close above and below; increments are nonnegative, and Λ is uniformly continuous on the compact permitted parameter range. This proves the displayed identity.

Chernoff and a finite cover of any mass-bounded weakly compact collection of measures give the upper exponential rate with lower semicontinuous functional

    J(μ)=sup_continuous θ<θ_+ { ∫θ dμ−∫Λ(θ(z)) dz }
        = ∫_0^a I(f(z)) dz + θ_+ μ_s([0,a]),

where μ=f dz+μ_s is its Lebesgue decomposition. The first inequality of the equality is pointwise Fenchel plus the singular bound. For the reverse, restrict the sup to a compact θ range [−K,θ_+−1/K] containing zero. Maximize pointwise on the absolutely continuous part and take θ=θ_+−1/K on a Lebesgue-null carrier of μ_s. This measurable bounded choice can be approximated by continuous tests with the same range in L¹ of the finite measure μ+Leb (Lusin followed by continuous bounded extension, or standard density of continuous functions); continuity of Λ on the compact range proves the reverse inequality for the truncated pointwise maxima. Monotone convergence as K→∞ proves equality. For the finite-cover Chernoff argument, each point of a compact set with rate at least q admits a continuous test with functional value >q−ε; strict inequality remains in a neighborhood, and a finite subcover suffices.

A matching lower estimate needed here holds for any positive bounded piecewise-constant slope profile, with cumulative piecewise-linear height. For each block choose θ by Λ'(θ)=target slope, and exponentially tilt its product weights. Under the combined block tilt, each normalized block sum converges to its specified slope times block length, by differentiability of the block PF moment formula and Chernoff. This works despite shared boundary states because the finite-block matrix comparisons are uniform. The likelihood ratio on the event of correct block sums has exponent approaching minus the sum of block lengths times I(slope), as the allowed errors shrink. At sufficiently fine fixed block mesh, nonnegative increments and target bounded slopes imply uniform cumulative proximity from closeness of endpoint block sums alone. Thus the upper and lower estimates suffice for the unique path selection below. The two independent axes have additive rates and the analogous vertical Legendre function; all estimates uniform over the finite origin residues.

## 5. Deterministic upper obstacles and their unique rate minimizers

For horizontal exits define

    φ_x(z)=c−R(a−z,b),  0≤z≤a.

For vertical exits use φ_y(z)=c−R(a,b−z). Each obstacle is continuous, convex, nondecreasing, with φ(0)=c−R(a,b)>0. The convexity follows from concavity of R. Under a capped representative, total axis increment mass is ≤M/n, hence weak compactness. On the event of all conditional bulk lower estimates in §3, every weak limiting horizontal axis increment measure μ must satisfy

    h(z)=μ([0,z]) ≤ φ_x(z) for 0≤z<a,
    h(a−) ≤ φ_x(a).

Indeed at every continuity point z strictly before the terminal axis endpoint, use the single-source lower bulk estimate for the remaining rectangle of positive scaled dimensions. The actual capped far corner cannot exceed c; hence the inequality. Take right limits for discontinuities and left limit at the terminal endpoint. The origin value is J0/n→0, so a possible initial atom is likewise constrained by the right limit. An atom exactly at a is not excluded by an interior bulk lower estimate; only total mass ≤c is required. This is harmless: removing any singular mass preserves all upper constraints and reduces J strictly by θ_+ times the mass. Consequently any minimizing measure for these relaxed feasible constraints is absolutely continuous; no endpoint atom can minimize. The same applies vertically.

For either obstacle φ:[0,L]→positive reals, write U for its axis PF speed and I for its axis rate. The deterministic minimizer of ∫ I(h') over nondecreasing absolutely continuous h starting at zero and below φ is as follows.

If the line Uz lies below φ for all z, take h*(z)=Uz. Otherwise let

    v=min_{0<z≤L} φ(z)/z,

and t0 the first minimizing point. Then 0<v<U, and this tangent from the origin supports the convex obstacle at t0. Follow the line vz up to t0, then follow φ while its slopes stay below U, and at the first point t1 where the subgradient reaches/crosses U continue with the supporting tangent line of slope U. If the obstacle never reaches U, follow it to the terminal endpoint; if a kink at t0 crosses U, t1=t0. This definition, including one-sided endpoint slopes, is well-defined by convexity: the supporting line from the origin is below φ, and the final tangent with slope U is too. The resulting h* is convex, Lipschitz, with slopes between v and U.

Proof of optimality: let p(z)=I'(h*'(z)) at a.e. z. Choose a monotone representative, with p≤0 since h*'≤U, and its derivative measure dp nonnegative supported on contact {h*=φ}, including any slope jumps. The tangent inequalities for the convex I give for any competing AC h

    ∫ I(h')−∫ I(h*') ≥ ∫ p(h'−h*')
    = p(L−)(h(L)−h*(L)) − ∫_(0,L) (h−h*) dp ≥ 0.

The initial difference is zero. If p(L−)<0, the terminal h* is on φ and h(L)≤h*(L), so that endpoint term is nonnegative; otherwise it is zero. The integral is nonnegative since dp supported on contact, h≤φ there. Strict convexity implies equality only if h'=h*' a.e., hence h=h*. In the feasible-U-line case the zero minimum is plainly unique. Any singular measure has strictly larger cost than its feasible absolutely continuous density part, as above. Thus these are unique rate minimizers even in the relaxed weakly compact feasible measure problem.

## 6. Conditional axis concentration and full physical limit

Write h_x*,h_y* for the two obstacle solutions. The scaled profiles (1−η)h* have a uniform strict feasibility margin: because h*≤φ, φ−(1−η)h*≥ηφ(0)>0. Their slopes are bounded positive (both U and the tangent v are positive), and their rates converge to the optimal rates as η↓0 by continuity of I on the relevant compact positive slope interval. Approximate the scaled functions by increasingly fine polygonal averages of their derivatives; they converge uniformly and their rates converge (or use Jensen for the upper bound and lower semicontinuity). Then the positive block-slope lower estimate of §4, the uniform bulk upper LLN, and the strict margin give

    liminf n^−1 log E_unbounded N ≥ −[J_x(h_x*')+J_y(h_y*')].

Here the factor N≥κn on those events changes no exponential rate, and the lower estimate holds separately for each J0. The earlier coarse denominator lower bound exp(−C n) also follows from this argument using small positive linear slopes rather than h*.

For the matching upper bound and concentration, capped axis measures lie in a fixed mass-bounded compact set. Outside an arbitrary weak neighborhood of the minimizing pair, the relaxed feasible set is compact and the lower semicontinuous sum rate has a strictly positive gap above the unique optimum. The feasibility set is weakly closed: cumulative values converge at continuity points of the limiting measure, then use right limits for z<a and the terminal left limit. Every possible subsequential cluster point of capped axis pairs satisfying the uniform interior bulk lower estimates (with errors tending to zero) is in that set. Hence such axis pairs outside the neighborhood are eventually inside an arbitrary small open neighborhood of the closed feasible bad set; the compact-cover Chernoff proof from §4 supplies an exponential bound with strictly higher rate than the denominator (one may choose the finite test cover first, then use the asymptotic cluster containment). The complementary bulk lower failure costs exp(−κ n²) and is negligible compared to the denominator, even after N≤O(n). One can use tolerances tending to zero slowly by diagonal selection; for any fixed desired weak neighborhood it suffices to choose small enough fixed bulk tolerance and fine positive mesh, by the same compactness argument, keeping its exp(−κ n²) estimate. This proves concentration of both axis measures under the actual capped law. Uniform cumulative convergence follows since the limiting measures have continuous cumulative functions; initial and terminal atoms vanish. All convergence is common to the finite J0 representatives, so their uncomputed mixture weights do not matter.

By the conditional upper/lower R estimates and the axis exit decomposition, the residual array has deterministic limit on compact subsets of the positive quadrant,

    G_*(x,y)=max {
      max_{0≤z≤x} [h_x*(z)+R(x−z,y)],
      max_{0≤z≤y} [h_y*(z)+R(x,y−z)]
    }.

For a lower bound approximate a degenerate maximizing exit by moving inside the strictly positive rectangle, using continuity of h* and R; for an upper bound the uniform estimates already include degenerate exits. This is exactly the earlier residual-shape proof with the linear unbounded axis profiles replaced by selected constrained ones. In particular G_*(a,b)≤c by feasibility. If c<G(a,b), at least one unconstrained line violates its obstacle, hence a selected profile has a contact (possibly at the terminal endpoint), so G_*(a,b)=c. At c=G(a,b)>R(a,b) the typical lines are feasible and their maximum is already c. Thus in both cases L(A,B)/n→c, and every orbit shift satisfies 0≤J≤M−L(A,B)=o_P(n). In the physical level projection replace J+G by G_*; as in the previous proof, the strict interior threshold determines a unique limiting profile and Lipschitz compactness transfers convergence uniformly. This proves a deterministic full height in the entire regime R(a,b)<c≤G(a,b).

Independent written review by the continuum research lane passed the speed-n² block lower-tail argument, conditional Harris upper estimate, PF block pressure and rate duality, obstacle minimization including endpoint atoms and kink cases, compact-cover Chernoff concentration, and residual/orbit projection. This extends the reviewed inactive-cap theorem to all caps strictly above the bulk threshold R(a,b).

## Remaining issue

Caps c≤R(a,b) can condition bulk events at speed n², invalidating the speed-n axis/typical-bulk method. A separate variational pressure argument may eliminate the global shift there, but this does not determine the residual surface. Do not infer deterministic full profiles or complete resolution of the primary source question for bulk-active caps. The prior homogeneous theorem covers that important special case; the genuinely inhomogeneous periodic residual law there remains open in this work.
