# K082 direct annular series and exact truncation bounds for every area-moment constant

## Source and scope

Kassel–Kenyon–Wu, *Random two-component spanning forests*, [arXiv:1203.4858v2, printed p.9 §6 item 1](https://arxiv.org/pdf/1203.4858v2#page=9) asks to compute the higher constants C_k in Theorem 8 for the uniform n×n square-grid unicycle, E(A_n^k)~C_k n^(2k−2), k>=2. The proof of Theorem8 itself already states C_k=C2 E_area²[theta^(k−2)] with theta scaled enclosed area. Repeating that expectation under an unspecified global law would not answer the question.

The internally reviewed K086 direct continuum prescription gives a genuinely more explicit series in fixed-annulus SLE laws and relative scalar heat traces, with an exact prefactor and an a posteriori **two-sided chart truncation bound** for every C_k. This avoids the moving-slit, conditionally targeted LERW recursion in the original K082 manuscript. It does not by itself provide certified finite-precision quadrature of the individual continuum chart integrals, so no numerical algorithm with a proven terminating error modulus is claimed.

## 1. Explicit reference annuli and heat trace

Use the unit square Q with Euclidean area one (open interior, closure for loops). For conformal-loop reference choose the same flat auxiliary square metric and chart construction from the reviewed K086 manuscript; the LC0 flux is unit Euclidean area, not the literal zero Levi-Civita curvature of a flat square. If needed for the source convergence theorem, uniformization/straightening as in K086 gives an admissible conformal approximation; the usual square grid area-squared measure has that same limit by the cited Kassel–Kenyon Theorem20, using nonzero unit area flux. Work on nonconstant simple loops; the noncollapse input for unit area flux in K085/K086 was proved by the dual Green pair-mass estimate. In fact constants do not contribute to k>=2 area terms.

Choose a countable partition of unity chi_i on the space of simple nonconstant loops in Q subordinate to compact polygonal annular charts U_i, with each support a positive distance from the respective artificial walls; physical boundary contacts may be treated by the charts of K086. These cutoffs are explicit distance-to-complement functions on a countable sequence of smaller curve-metric balls, normalized by their positive sum, as described in K086. For each annulus let m(U_i) denote the modulus (height/circumference convention). Let nu_i be the annular one-essential-loop law given directly by Benoist–Dubedat's SLE_8(2) exploration with the stated Fredholm determinant density and SLE_2 frontier, as specified in the K086 theorem. It is a fixed local reference law, not the unknown LC0 loop law in Q.

For any reference loop gamma put

    J_i(gamma)=int_0^infty [H_Q(t)-H_Q^gamma(t)-H_{U_i}(t)+H_{U_i}^gamma(t)] dt/t,

with unpinned Neumann heat traces including their zero mode, and pinned Dirichlet condition on gamma, as in K086. There is one loop and one annulus, so the zero-mode subtraction (1-k)(1−e^−t) is exactly zero. The chart support clearance gives absolute integrability and a uniform upper bound on exp(J_i) by the already reviewed trace-cancellation estimates. Let theta(gamma) be the ordinary Euclidean enclosed area, between zero and one.

## 2. Exact series with known normalization

Define for every i and integer k>=2

    B_{i,k} = [ |Q|/|U_i| ] m(U_i)
              integral chi_i(gamma) exp(J_i(gamma)) theta(gamma)^k d nu_i(gamma).

These are nonnegative finite numbers, given entirely in terms of the fixed reference annulus exploration and scalar operators on its sampled curve. The K086 identity with unit-area flux says the area-squared unnormalized CRST limit (partition sum divided by primal tree count) has local mass density [|Q|/|U_i|] exp(J_i) theta^2 m(U_i) dnu_i. Multiplying by theta^(k−2) and summing yields sum_i B_{i,k}.

The known finite normalization is

    z_n = (lambda_n/tau_n) E(A_n²)/n⁴  -> (1/8) C2,

since lambda_n/tau_n~n²/8 and the dual Green theorem gives E(A_n²)~C2 n². Hence sum_i B_{i,2}=C2/8 exactly. The area-moment identity of the source and monotone gluing in K086 give

    C_k = 8 sum_{i=1}^infty B_{i,k},     k>=2.

The exact known second constant is

    C2 = 512/pi^6 sum_{m,n>0 odd} 1/[m² n²(m²+n²)]
       ≈ 0.2811540299,

with the directed series tail from the original K082 manuscript. Equivalently C2/8 is the integrated square Dirichlet Green function. No unknown global LC0 distribution or normalization occurs in the new right hand side. Only explicit annular reference laws, heat traces, moduli and cutoffs occur. Independence of the choice of annular charts is inherited from the K086 normalization/identification theorem.

## 3. Rigorous two-sided truncation bounds

Since 0<=theta<=1, B_{i,k}<=B_{i,2} for every k>=2. Consequently every finite prefix yields

    8 sum_{i<=m} B_{i,k} <= C_k
      <= 8 sum_{i<=m} B_{i,k} + C2 - 8 sum_{i<=m} B_{i,2}.

The nonnegative bracket width tends to zero monotonically with m. This gives a common exact truncation error for *all* higher orders, with no spatial mesh rate or unknown tail of chart probabilities. If the finitely many chart integrals are supplied with certified numerical enclosures to arbitrary accuracy, choose m with the resulting upper bound on the displayed gap small enough and bound C2 by its known positive Fourier series. This conditional outer algorithm terminates because the total chart mass is exactly C2/8. Errors in individual chart integrals can be allocated summably and interval arithmetic gives rigorous brackets.

The weaker exact analytic assertion, with the integrals in their mathematical sense, does not require any computability assumption. It is a constructive alternative representation to the source's global unknown-law expectation and the earlier unverified joint moving-slit LERW recursion.

## 4. What is still not proved

To promote this to a **terminating certified numerical computation** of every C_k, one needs a proven procedure to integrate the sampled-annulus functional chi_i exp(J_i) theta^k dnu_i to arbitrary precision. K086 establishes the existence and continuity/clearance bounds of the local determinant factor and gives a direct stochastic exploration law, but supplies no effective numerical modulus for the annular SLE_8(2) frontier simulation nor certified quadrature of its moving-curve heat trace. Qualitative conformal convergence of finite annular forests alone does not yield a computable error rate. A countable positive series summing to a known normalization does give the truncation bracket above, but does not make its individual integrals automatically computable.

Possible routes investigated without closure:

* Simple finite mesh enumeration with Theorem 8 is a convergent sequence with unknown rate; even exact rational finite enumeration cannot on its own certify a limiting interval.
* The K239 integrated area intensity in the infinite plane does not determine the finite square constants: the free-boundary Green/minor ratio depends on the entire loop shape and position relative to the square, and high moments are sensitive to macroscopic loops.
* The finite line-bundle determinant coefficient quadratic in curvature isolates one-cycle forests and the two-mark Green identity only. Higher curvature Taylor coefficients mix in several-cycle configurations, so higher moments cannot be read off without a new separation argument.
* Assigning exact marked points with nonabelian puncture holonomies, or recursively covering with thin annuli, may provide further restrictions, but coefficient extraction, puncture removal and continuum reference event probabilities still require effective control. Mere lower semicomputability of local heat determinants is not sufficient to assert computability of the joint annular SLE integral.
* Standard quantitative LERW results concern specified simply connected chordal/radial settings, not the arbitrary moving inner slit sequence needed by the earlier K082 Wilson recursion. Zhan's qualitative Theorem6.1/§6.5 is for a fixed domain; its direct use on moving target trees is not independently justified.

Thus the direct series and exact outer truncation bounds are genuine additional progress. Under an explicit interpretation of "compute" as a representation by known fixed-annulus continuum operators they supply such a representation; under the stronger interpretation of closed evaluations or terminating certified numerical approximations of C_k>2, the source question remains partial. No novelty priority, specialist endorsement or end-to-end Lean verification is claimed.
