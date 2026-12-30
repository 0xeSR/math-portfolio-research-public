# K092 — no microscopic cycles for wired smooth magnetic forests in dimension three

Scope: nearest-neighbor unit-conductance lattice in a fixed bounded region of R³, lattice spacing h; the exterior is rooted (wired absorbing boundary). A smooth real one-form A with bounded C¹ norm on a fixed neighborhood of the closure of the bounded region gives the U(1) connection by line integration along lattice edges. The weighted cycle-rooted forest permits components that are trees attached to the exterior root. For every simple non-root cycle γ the weight is α(γ)=2−2cos∮γ A. There is C, independent of h and sufficiently small ε, such that for h≤ε,

    E[number of cycles of Euclidean diameter ≤ ε] ≤ C ε.

In particular the probability of any collapsing loop vanishes in the iterated mesh/diameter limit. This is a genuine dimensional result for smooth connections; it does not prove full geometric tightness or identify the 3D scaling law, and does not claim the same proof for free closed manifolds or dimensions ≥4. Source: Kassel–Kenyon, [Random curves on surfaces induced from the Laplacian determinant](https://arxiv.org/abs/1211.6974), §6 item 7; the finite bundle matrix-tree identity is their Theorem 3.

## 1. Cycle probability and scalar comparison

For a finite vertex domain G in the mesh, take the killed walk with step probabilities 1/6 on lattice neighbors and absorption when it exits G. Write L_G=6I−Adj_G. The diagonal retains all six conductances, including those to the exterior. The analogous magnetic Dirichlet operator is L_G^A. The bundle matrix-tree theorem expresses det L_G^A as the weighted forest sum described above. Therefore the exact probability that a fixed unoriented simple cycle γ is a component cycle is

    P(γ) = α(γ) det L_{G\Vγ}^A / det L_G^A

(the cycle edge conductances are one). Remaining vertices can attach to the pinned cycle or the exterior or form distinct magnetic cycles. For any finite subdomain D the scalar/magnetic determinant comparison is

    log(det L_D^A / det L_D) = Σ_l m_D(l) (1−cos θ_l),

where the sum runs over unrooted random-walk loops counted with multiplicities, or equivalently over lengths t≥1 and rooted walks with weight 6^{−t}/t. It follows by expanding tr log(I−P) since the killed scalar transition has spectral radius <1, and magnetic powers are dominated entrywise in absolute value by its scalar powers. The right side is nonnegative and decreases when D shrinks. Hence, writing G_G for the inverse of L_G and using Jacobi's identity,

    P(γ) ≤ α(γ) det G_G[Vγ,Vγ].                        (1)

All identities remain valid even if α=0 for some cycles; the pinned scalar Laplacian is strictly positive.

Now suppose γ lies in a box of side O(R) in lattice units, at distance at least R from the complement of a larger local box B (side O(R)), where R≥1. Another determinant expansion gives

    log det G_G[Vγ] − log det G_B[Vγ]
    = m_G(loops visiting Vγ) − m_B(loops visiting Vγ)
    ≤ m_Z³(loops visiting the inner box and exiting B).   (2)

This is true even if B extends outside G. Indeed every full-domain loop counted in the intersection with B cancels; the remaining positive mass is bounded by the loop measure on the whole lattice. The diagonal degree factors cancel, and the positive infinite-volume loop mass in (2) has a universal bound, as proved next. Equations (1)–(2) imply P(γ)≤C α(γ) det G_B[Vγ,Vγ].

## 2. Uniform annular random-walk loop measure

Use lattice units and let E be a cube of side O(R), separated from the outside of B by distance R. A t-step random-walk loop rooted at x hitting E and exiting B must have maximal displacement from x at least max(R/2,dist(x,E)). For simple nearest-neighbor walk in Z³ we use the standard Gaussian heat-kernel upper bound and exponential bound on maximum displacement (both follow from Fourier estimates/standard Chernoff maximal inequality). Splitting a return path at floor(t/2), using reversibility for the last half, the probability of a return plus maximal displacement ≥a is at most Ct^(−3/2) exp(−c a²/t) (for a>t the event is impossible). Summing over all x and using t≤R² gives

    Σ_x P_x(X_t=x, hits E, exits B)
       ≤ C R³ t^(−3/2) exp(−c' R²/t).

Indeed the exponential with max(R/2,dist(x,E)) is bounded by the product of two exponentials with half their exponents, and the lattice Gaussian sum around the cube is O((R+√t)³). After multiplying by 1/t and summing t≤R² this is O(1) by the substitution v=R²/t (or dyadic grouping).

For t≥R² drop the exit condition. By splitting into first or last half and using the maximum transition probability for the complementary half,

    Σ_x P_x(X_t=x, visits E) ≤ C t^(−3/2) Σ_x P_x(τ_E≤t/2).

The latter sum is ≤ C R (t+R²). Here is a direct occupation proof. After any hit of E by time t, the walk has expected occupation of a cube enlarged by O(R) over the next cR² steps at least c'R², by the maximal inequality for the increments (choose a sufficiently small fixed c). Sum the occupation over all starts using the doubly stochastic transition kernel: it equals |enlarged cube|(t+cR²+1) ≤ C R³(t+R²). Divide by c'R². Thus Σ_x P_x(τ_E≤t/2)≤C R(t+R²). The long-time loop mass is bounded by

    C R Σ_{t≥R²} (t^(−3/2) + R² t^(−5/2)) = O(1).

Combining proves uniformity in (2). The transience exponent d>2 is essential to the last estimate.

## 3. Local second moment identity and area bound

For the local box B, replace A by sA, s∈R. Expand at s=0:

    det L_B^{sA}/det L_B = 1+s² Σ_γ (∮γ A)² det G_B[Vγ,Vγ] + O(s⁴),

since only one-cycle configurations contribute to the quadratic coefficient; pure rooted trees have constant weight. Comparing with the random-walk loop log determinant expansion yields the exact identity

    Σ_γ (∮γ A)² det G_B[Vγ,Vγ] = 1/2 Σ_l m_B(l) (∮l A)².      (3)

All finite-domain operations are justified by the exponential killed-walk length tail; the edge integrals are bounded and derivatives can be summed near s=0. In particular α(γ)≤(∮γ A)².

We claim the right-hand side ≤C h⁴ R⁴. Here the physical box has side O(hR), and A and its first derivatives are bounded uniformly in a fixed extension neighborhood (choose ε small). Root a t-step closed walk at lattice site x, and subtract the constant one-form A(hx) without changing its closed-loop integral. For a step from z to z+e, denote the centered line integral along its physical edge by a_x(z,z+e). Its square is at most C h⁴ (|z−x|+1)², by the Lipschitz derivative bound; the conditional mean of this increment is at most C h² in absolute value, because averaging opposite unit directions cancels the constant part and the remainder for each edge is O(h²). Stop the increments as soon as the walk exits B (and include the exiting increment if desired). The same estimates hold for increments with the indicator that the previous point is still before stopping. By the martingale variance identity, E|X_j−x|²=j for unrestricted simple walk, and the inequality |Σ drift|²≤C h⁴ t², the expected squared integral of a stopped path of length at most t is ≤C h⁴ (t+1)². In bounding the martingale variance, E[1_{j<τ_B}(|X_j−x|+1)²]≤C(j+1); no estimate on conditioned path length is needed.

Split a rooted killed closed path at floor(t/2); its integral squared is at most twice the sum of the two half integrals squared. The second half is likewise bounded by reversing the path (the reversed edge signs do not change squares). For the first half use the unconditioned stopped-walk estimate above, times the maximum killed transition probability for the remaining half. For t≥2 this transition bound is Ct^(−3/2) exp(−ct/R²); to see it for t comparable to or larger than R², use the Dirichlet spectral gap ≥c/R² of a cubic box (absolute transition-matrix spectral radius obeys the same contraction, by Perron–Frobenius or lattice bipartiteness) (the discrete sine eigenfunctions, or a one-coordinate Poincaré inequality), split the kernel into three time intervals, take ℓ² row norms via the scalar heat kernel bound on the two outside intervals, and apply spectral decay in the middle. For t below R² the same formula with a larger constant follows directly from the unrestricted heat kernel bound. Therefore

    E_x[(∮A)²; X_t=x, τ_B>t] ≤ C h⁴ t² · t^(−3/2) exp(−ct/R²).

The t=1 contributions vanish because there are no self-loops, and t=2 loops have zero integral as backtracks. There are O(R³) roots. Summing the bound with loop weight 1/t gives

    Σ_l m_B(l)(∮l A)² ≤ C h⁴ R³ Σ_{t≥2} t^(−1/2)e^(−ct/R²) ≤ C h⁴ R⁴.

This proves the claim. Notice that simply bounding the integral by diameter × length would give the wrong mesh power. The subtraction of the starting-point constant gauge and the martingale estimate are essential.

## 4. Global estimate

Take R=ceil(ε/h)≥1, so hR≤2ε. Cover the bounded physical domain by cubes of side R lattice units (only O(ε^−3) are needed for h≤ε); for each one use an inner enlarged cube and a larger cube B separated by distance R. Every cycle of physical diameter at most ε, with a vertex in the original cube, lies in its inner enlargement. Sum (1)–(3) over all simple cycles in each such cube. The expected count contribution is at most C h⁴ R⁴≤C ε⁴ per cube. Overcounting cycles can only increase this bound. Summing over O(ε^−3) cubes proves the result.

This is a written proof relying on the standard lattice heat-kernel/maximal estimates, spectral bound for a cube and matrix-tree identity. The argument does not assume a known three-dimensional loop-erased-walk scaling law. AI assistance was used in developing the proof. A separate internal AI-assisted mathematical review passed for the written proof, not specialist peer review or end-to-end formal verification.

## 5. Extension to the closed three-dimensional torus with a smooth nontrivial connection

The same no-small-cycles theorem holds for the free (no root) nearest-neighbor lattice torus of side n and spacing h=1/n, with a smooth periodic real one-form A on the unit torus whose curvature is not identically zero. More generally assume the smooth covariant derivative has no nonzero global parallel section. Only local trivializations of the connection near each small box are used. In the free case det L_G^A is strictly positive for all large n, and the cycle probability is exactly α(γ) det (L_G^A)^(-1)[Vγ,Vγ]. The scalar inverse on the whole torus is singular, so replace §1 comparison as follows.

### Uniform scaled magnetic spectral gap

For the smooth nontrivial connection there is c>0 such that λ_min(L_G^A)≥c/n². If otherwise, take functions f_n on the mesh normalized by h³ Σ|f_n|²=1 and with covariant discrete energy

    h Σ_{edges x→y} |f_n(x)−e^{i∫_{xy} A}f_n(y)|² →0.

Because |e^{i∫ A}−1|≤C h, ordinary energies h Σ|f_n(x)−f_n(y)|² are uniformly bounded. Piecewise affine interpolation on a fixed shape-regular tetrahedral subdivision of cubes consequently gives uniform H¹ norm bounds; its L² distance from piecewise constant interpolation is O(h) in norm. Rellich compactness on the compact torus gives a strongly L² convergent subsequence to f of norm one. Forward finite differences of the piecewise constant arrays converge weakly to the distributional derivatives of f by discrete integration by parts. The covariant differences differ from these by ±i A_j f plus an L² error tending to zero, by smoothness of A and strong L² convergence. The covariant differences tend to zero by the energy assumption. Thus f is a nonzero weak parallel section. Since ∂_j f=±i A_j f and A smooth, f is regular by repeated distributional differentiation (or solve the first-order equations); |f|² has zero gradient and is constant. Commuting derivatives implies (∂_i A_j−∂_j A_i)f=0. Nonzero curvature somewhere is impossible. Flat nontrivial holonomy similarly precludes a nonzero global periodic parallel section. This proves the gap by contradiction.

### Magnetic determinant comparison on the free torus

Take the lazy magnetic walk P_G^A=I−L_G^A/12, which is a positive semidefinite contraction with spectral radius ≤1−c/n² (rescale c). The factor 12 is valid for six-neighbor L_G^A whose spectrum lies in [0,12], by energy positivity and the adjacency norm bound. For local Dirichlet domains use the same principal submatrices of P; these are also positive semidefinite, and their scalar analogues are killed lazy walk kernels. The diagonal determinant factors match. For a set of cycle vertices T⊂B, expansion of the logarithmic determinant gives

    log det (L_G^A)^(-1)[T,T] − log det (L_B^A)^(-1)[T,T]
        = Σ_{t≥1} (tr(P_G^A)^t − tr(P_{G\T}^A)^t − tr(P_B^A)^t + tr(P_{B\T}^A)^t)/t.

For t≤n² the absolute value of each numerator is bounded by the scalar lazy-walk rooted mass of loops on the torus visiting T and leaving B, since all other walks cancel exactly (including holding steps). Choose ε small enough that the inner and outer boxes lie in embedded torus coordinate patches and h≤ε. The same estimates of §2 apply for all t≤n²: the torus lazy heat kernel is ≤Ct^(−3/2) up to n², by summing the infinite-lattice Gaussian kernel over translates; the torus maximum displacement is bounded by the displacement of the lifted increments; distance to the inner box is the torus distance, and sums of the corresponding Gaussian bounds have the same volume estimates. The occupation proof of the hitting bound is unchanged by double stochasticity on the torus. Thus the short-time contribution is bounded by a constant.

For t>n² the local trace difference is nonnegative by eigenvalue interlacing for the positive semidefinite P_B^A and its principal submatrix. The global trace difference is at most tr(P_G^A)^t. The gap gives, for t≥n²,

    tr(P_G^A)^t ≤ (1−c/n²)^(t−floor(n²/2)) tr(P_G^A)^floor(n²/2)
               ≤ C exp(−c' t/n²).

The last trace is bounded by the scalar trace via absolute values of the closed path expansion, and the scalar torus trace at half the mixing scale is O(1) by the heat-kernel bound. Summing this estimate divided by t gives O(1) uniformly in n. Hence det (L_G^A)^(-1)[T,T] ≤ C det (L_B^A)^(-1)[T,T]. The local magnetic-to-scalar loop comparison of §1 is valid on B with an exterior root and gives det (L_B^A)^(-1)[T,T]≤det L_B^(-1)[T,T]. We recover the same comparison as (1)–(2) with a constant depending on the connection's scaled gap. The local second-moment argument and box cover of §§3–4 now go through unchanged, proving E[# cycles diameter≤ε]≤C_A ε for the free cubic torus in dimension three.

Conclusion: the uniform CRSF model can have only collapsing cycles, while smooth nontrivial magnetic CRSFs in dimension three have no collapsing cycles in the iterated limit. This resolves a specific previously uncovered microscopic issue, not the full scaling limit (macroscopic curve tightness and law remain open). The free torus claim is for globally periodic smooth A or a fixed connection for which the stated uniform spectral bound is separately established. The same expansion is not claimed for dimensions ≥4.

A separate internal AI-assisted mathematician reconstructed the written proof and independently checked both wired and free results (see review). The separate exact rational program verify_cycle_identity.py verifies the one-cycle determinant coefficient identity on 120 finite weighted examples. Neither the random-walk estimates nor the continuum limit are fully Lean formalized.
