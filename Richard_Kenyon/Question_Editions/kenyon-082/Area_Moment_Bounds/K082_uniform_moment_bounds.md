# K082 — explicit two-sided all-order bounds on the area moments

The original question is Kassel–Kenyon–Wu, [Random two-component spanning forests, Thm 8 and §6 item 1](https://arxiv.org/pdf/1203.4858v2#page=9): compute constants C_k satisfying E(A_n^k)~C_k n^(2k−2). This note gives new explicit inequalities on every constant, not their exact evaluations. In particular neither the prior moving-slit conditional LERW representation nor a numerical SDE approximation is needed to prove the inequalities. Use the Green normalization g_Q of K082 and Theorem 1 of the original article, and write C_2 for its already evaluated constant. Here Q=(0,1)^2.

**Theorem.** For every integer k≥2,

    C_k ≥ (72/(100·1024²)) · 256^{−(k−2)}.

For k≥4,

    C_k ≤ 4π/[k(k−1)] + 2 C_2 (3/4)^{k−2}.

Thus every moment is bounded by explicit elementary quantities, including a polynomial upper bound on the high moments. These are not claims of optimal constants or the asymptotic rate as k→∞.

## Finite marked representation

For the dual rooted forest with exterior wired, write G_n(i,j)=Σ_F w(F) 1_{i,j∈Σ(F)}/τ_n, where Σ is the component excluding the exterior. Theorem 3 of the primary paper is this exact identity. More generally A_n^{k} expands as a sum of the indicators that ordered k marks, with replacement, lie in the floating component. Hence C_k is the limit of the corresponding step-function integral, multiplied by the inverse normalization λ_n/(τ_n n²)→1/8. For any k marks their joint unnormalized inclusion weight is at most min_{i<j} G_n(i,j). Off-diagonal Green convergence and the integrable logarithmic envelope (K082) therefore give

    C_k ≤ 8 ∫_{Q^k} min_{i<j} g_Q(x_i,x_j) dx_1…dx_k.     (1)

For the lower bound condition first on two distinct floating marks u,v. Wilson's rooted algorithm starts with the conditional LERW connecting them. If K_n is that branch, each subsequent mark is successful whenever its walk hits the growing floating branch/tree before the exterior. The existing tree only grows after each success. Every successive uniform mark (with replacement) therefore has conditional success probability at least the spatial average h_n of the hitting probability of the *initial* branch K_n. This holds at every stage irrespective of the distribution of newly added branches. The probability all r=k−2 subsequent marks succeed is at least h_n^r. Only convergence of the initial two-mark LERW and associated harmonic hitting measure is required to turn this into a continuum bound. This convergence follows from Zhan arXiv:0809.2230 Thm 6.1 and the usual Beurling comparison with the fixed connected limiting slit (or the proof of the moving set comparison using just stopped walks, no erasure after the first branch is needed). Compactness of that slit and positive clearance from the exterior are almost sure. Dominated convergence applies to the bounded h_n^r against the Green envelope. Consequently

    C_k ≥ 8 ∫_{Q²} g_Q(u,v) E[(∫_Q P_z(BM hits K before ∂Q) dz)^r] du dv.     (2)

This derivation uses the established initial branch limit only and does not assume convergence of the successive conditioned LERW branches.

## Quantitative positive lower bound by a connected slit capacity estimate

Take u in the disk of radius 1/32 about (1/4,1/2) and v in the disk of radius 1/32 about (3/4,1/2). Any path K connecting them has a connected initial subarc K' from u to the first exit of the disk B(u,r_0), r_0=1/16. Its points have distance >1/8 from the square boundary. Parametrize first passages through the circles of radii r∈[0,r_0] centered at u. Push forward normalized Lebesgue measure dr/r_0 by that first-passage map to a probability ν on K'. The map is measurable (the initial simple continuous path has a continuous radius function). For y at radius r from u, |z-y|≥||z-u|−r|. The positive square Green kernel is dominated by the disk-of-radius-2 Green with pole y centered at y, namely (2π)^{-1}log(2/|z-y|), by domain monotonicity. Thus

    V(z)=∫g_Q(z,y)dν(y) ≤ (2π)^{-1} (1+log(4/r_0)) < 1.

The integral bound holds uniformly: the maximum of r_0^{-1}∫_0^{r_0}log(2/|s−r|)dr over s≥0 is at s=r_0/2, with displayed value. The uniform logarithmic-integrability bound for |s−r|<ε also proves continuity of V, by truncating the logarithmic singularity and taking ε↓0. V is harmonic outside K', nonnegative and zero on ∂Q. The maximum principle (or bounded optional stopping) gives h_K(z)≥h_K'(z)≥V(z), because the boundary payoff V|K'≤1. No smoothness/capacity convention for the slit is needed. Integrating and invoking domain monotonicity for the torsion function,

    ∫_Q V(z)dz=∫_{K'}∫_Q g_Q(z,y)dz dν(y) ≥ (1/8)^2/4=1/256,

since for every y in K' the square contains the centered disk of radius 1/8, whose torsion at its center is radius²/4. Thus every initial path for the selected marks has averaged hitting probability ≥1/256.

Finally g_Q(u,v)≥g_{B((1/2,1/2),1/2)}(u,v)≥1/100 throughout these two disks. In unit disk coordinates a,b, one has |a|,|b|≤9/16, |a−b|≤9/8, and

    |(1−a conjugate(b))/(a−b)|² = 1+(1−|a|²)(1−|b|²)/|a−b|² ≥ 1+1/3.

The last fraction is (1−81/256)²/(81/64)=30625/82944>1/3. Hence g≥log(4/3)/(4π)≥1/(16π)>1/100, using log(1+x)≥x/(1+x). Each selected disk has area π/1024≥3/1024. Substitute into (2). This gives the lower bound exactly claimed.

## Upper bound by opposite boundary marks

The square Green kernel is bounded by that for the infinite vertical strip S=(0,1)×R. In coordinates x=(a,b), y=(c,d), its explicit kernel is

    g_S(x,y)= (4π)^{-1} log[(cosh(π(b−d))−cos(π(a+c)))/(cosh(π(b−d))−cos(π(a−c)))].

This follows by mapping the strip conformally to the half plane using z↦exp(iπz). If a≤1/4 and c≥3/4, the denominator inside the logarithm is at least one, and numerator minus denominator is 2 sin(π a)sin(π c). By log(1+x)≤x and sin θ≤θ for θ≥0, it follows that g_Q(x,y)≤(π/2)a(1−c).

For k≥4, reserve the first two uniform marks X_1,X_2. For the remaining n=k−2 marks set U=min horizontal coordinate, V=1−max horizontal coordinate. On the event U≤1/4, V≤1/4 choose the two distinct extreme marks and bound the minimum in (1) by (π/2)UV. On the complement use g_Q(X_1,X_2); this pair is independent of the complement and has expectation C_2/8. By the elementary uniform order-statistic joint density n(n−1)(1−u−v)^(n−2) on u,v≥0,u+v≤1, E(UV)=1/[(n+1)(n+2)]. The complement has probability ≤2(3/4)^n by the union bound. Substitution into (1) gives C_k≤4π/[(k−1)k]+2C_2(3/4)^(k−2), as asserted.

## Scope and verification

This is a written continuum argument with explicit constants. The initial two-point LERW limit and discrete Green estimates are established literature inputs. The extra high-order lower bound avoids conditional convergence of moving slit branches. No end-to-end Lean proof or exact full evaluation of C_k is claimed. AI assistance was used in developing and checking this note.

A separate written review reconstructed the constants and supplies a stronger discrete-only proof of the lower bound in K082_independent_bounds_review.md, avoiding even initial LERW convergence. Both arguments remain scoped to explicit bounds, not exact evaluation of the requested higher moments.
