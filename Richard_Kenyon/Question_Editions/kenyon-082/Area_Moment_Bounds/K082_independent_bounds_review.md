# K082 independent check and discrete lower-bound strengthening

## Verdict

The displayed bounds in root_k082/K082_uniform_moment_bounds.md have correct constants and proof structure. All-order inequalities are partial progress, not exact determination of the constants. A stronger version of the lower-bound argument avoids **all** LERW convergence, including the initial branch. It needs only finite Wilson's algorithm and the usual lattice Green-kernel estimates.

For the upper estimate, the two extreme marks on opposite sides of the central strip give denominator at least 1, numerator minus denominator exactly 2 sin(pi a) sin(pi c); the coefficient pi/2 is correct. If n=k-2 independent uniform coordinates remain after reserving the first pair, E(UV)=1/[(n+1)(n+2)] and the complementary event probability is at most 2(3/4)^n. Independence of the reserved pair supplies the factor C2 precisely. The factor 8 is from KKW's tree-to-unicycle normalization. Each selected disk has area pi/1024 >=3/1024. Its unit disk coordinate has modulus <=9/16, and the two coordinates differ by <=9/8. (1-81/256)^2/(81/64)=30625/82944>1/3, giving Green >= log(4/3)/(4pi)>=1/(16pi)>1/100. The potential envelope maximum is (1+log64)/(2pi)<1. Torsion in a radius 1/8 disk is 1/256. Thus the lower prefactor 8*(3/1024)^2/100 is 72/(100*1024^2), exactly as asserted.

## Discrete strengthening of the lower bound

Let mesh delta=1/n and the squared-grid Dirichlet graph have vertex centers representing faces and wired exterior. Let G_delta be the inverse unnormalized graph Laplacian, with the normalization of KKW and continuum limit g_Q=(-Delta)^(-1). Use two interior marks u_delta, v_delta in the two selected disks. Every simple lattice branch connecting them contains a nearest-neighbor initial segment leaving B(u_delta,r0), r0=1/16, with all vertices before and including that exit at distance >1/8 from the exterior for all sufficiently small delta. For every r in [0,r0], choose the first vertex y_delta(r) whose distance from u_delta is >=r; then r <= |y_delta(r)-u_delta| <= r+delta. The pushforward nu_delta of dr/r0 is a probability supported on these vertices. For any z and t>=0,

    nu_delta({y: |z-y|<=t}) <= min(1,2(t+delta)/r0).

Indeed the reverse triangle inequality implies ||z-u_delta|-r| <= t+delta, so only a radial interval of length at most 2(t+delta) contributes. This is uniform over every possible path. Let

    V_delta(z) = sum_y G_delta(z,y) nu_delta(y).

Claim limsup_delta sup_z V_delta(z) <= (1+log(4/r0))/(2pi) < 1, uniformly over all branches and selected marks. To see this, fix epsilon>0. On |z-y|<=epsilon use the lattice Green estimate 0<=G_delta(z,y)<=C+(1/2pi)log(2/(|z-y|+delta)), increasing the constant if needed. The above ball-mass bound and layer cake make this near-diagonal contribution O(epsilon log(1/epsilon)+delta log(1/delta)), uniformly. Indeed for the logarithm, bound by the value at epsilon times the ball mass plus the integral over s in [0,epsilon] of the ball mass divided by s+delta. On |z-y|>epsilon, uniform off-diagonal convergence to g_Q on the closed square with source y in the fixed interior compact set gives G_delta<=g_Q+o_delta(1). This standard lattice Green convergence follows from the square potential kernel asymptotic and discrete harmonic measure convergence; uniformity follows from compactness of off-diagonal pairs and the boundary barrier estimate. In fact one can avoid square boundary convergence completely here: compare by domain monotonicity with the lattice disk of radius 2 centered at y. Its unnormalized Green function is (E_z a(X_tau-y)-a(z-y))/4, with a the SRW potential kernel in lattice units. At exit the radius lies in [2/delta,2/delta+1], and a(w)=(2/pi)(log|w|+c)+O(|w|^{-2}) off zero. Thus for |z-y|>=epsilon the disk Green equals (1/2pi)log(2/|z-y|)+O(delta+(delta/epsilon)^2), uniformly. For all z the same potential kernel formula with a(0)=0 supplies the logarithmic envelope. This is sufficient for the displayed claim and needs no square Green convergence except at the final selected marked pairs. Consequently the regularized integrand is bounded by

    (1/2pi) log(2/max(epsilon, ||z-u_delta|-r|-delta)) + o_delta(1)

on the far set (bound by the full integral over r, which is nonnegative). With epsilon fixed the regularized log changes by at most O(delta/epsilon) if delta is removed; the full integral remains <= integral of unregularized log. That integral is maximized at |z-u_delta|=r0/2, or equals 1+log(4/r0) after division by r0. Send delta to zero then epsilon to zero, proving the claim.

For sufficiently fine mesh V_delta<=1 everywhere. V_delta is nonnegative, discrete harmonic away from nu_delta's support, and vanishes at the wired vertex. Discrete optional stopping at the initial branch K_delta or boundary gives

    P_z(hit K_delta before boundary) >= V_delta(z).

This holds even for z already on K_delta. The spatial average over retained faces gives

    delta^2 sum_z V_delta(z)
      = sum_y nu_delta(y) (delta^2 sum_z G_delta(z,y))
      >= 1/256 - o(1).

The last inequality follows uniformly for y on the fixed interior compact set from finite-difference convergence of discrete torsion to square torsion (or comparison with the centered discrete disk, whose torsion is asymptotic to 1/256 by the usual radial quadratic martingale). For the disk alternative use |X_t-y|^2 - delta^2*t for SRW; E(tau)=delta^{-2}E|X_tau-y|^2 >= delta^{-2}(1/8)^2, and inverse unnormalized Laplacian equals 1/4 times the walk occupation matrix. Thus even the torsion convergence may be avoided: delta^2 sum_z G_delta(z,y) >= 1/256 exactly if the centered radius-1/8 disk stays within the graph.

Wilson's algorithm conditioned on the first two floating marks gives one such initial branch. Every later uniform mark succeeds with conditional probability at least the spatial average of the initial-branch hitting function, regardless of future branches. Repeated marks are allowed. Therefore conditional probability all r=k-2 later marks succeed is at least (1/256-o(1))^r. Integrating the exact pair Green mass over the two selected disks and using ordinary Green convergence and normalization proves the stated lower constant C_k >= [72/(100*1024^2)]*256^(-(k-2)).

No convergence of any discrete LERW curve has entered the argument.

## Exact computability status

The audited finite marked recursion is an exact rational calculation at each mesh. KKW's Theorem 8 gives existence of the limiting constants but not a rate; existence alone does not provide a certified algorithm for the real limit. Existing continuum representation is conditional on moving-slit targeted LERW convergence, and even a qualitative proof would not supply a numerical error bound. The published [Binder–Richards convergence-rate approach, arXiv:1205.5734](https://arxiv.org/abs/1205.5734) concerns a simply connected-domain Loewner convergence situation with driving convergence and regularity hypotheses; it does not by itself certify arbitrary successively sampled slit domains. Zhan's [finitely connected domain paper](https://arxiv.org/abs/math/0610304) supplies qualitative local driving/curve coupling, not an explicit global rate for these random boundaries. Thus no exact evaluation or guaranteed continuum discretization modulus is established by these results. A useful reduction for the required next step is a quantitative coupling of the initial and subsequent branch trees at finitely many random marks plus an explicit Beurling stability bound for the hitting integrals. Exact finite enumeration, Monte Carlo concentration, and ordinary Dirichlet approximation separately do not bridge that coupling gap.
