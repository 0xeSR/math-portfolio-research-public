# K147: one fixed positive zero-radius weight law realizes every finite number of macroscopic giant faces on different subsequences

A strengthening of K147_zero_radius_no_normalization.md. It makes the exceptional regime even less rigid: for a single strictly positive weight sequence of radius zero, subsequences with exactly q equal-size macroscopic giant faces exist for every fixed integer q≥2, with explicit continuum contour laws. The same fixed law also has the Brownian subsequence of the companion note. This is not a classification of all arbitrary weights.

## Exact finite q-face sector

Fix q≥2 and take an even integer K≥4. Set N=qK/2, width W=K−2 and the prescribed number L=qW/2 of southeast steps. Consider words of length N in the unit-boundary KMSW encoding with exactly q faces all of degree K. Write the rth face in chronological order as (−i_r,W−i_r), and let H_r be the number of southeast steps strictly preceding it. Every word corresponds bijectively to integer data satisfying

    0≤i_r≤W,  Σ_r i_r=L,
    0≤H_1≤...≤H_q≤L,
    I_r≤H_r≤(r−1)W−I_(r−1),     I_r=Σ_(a≤r)i_a, I_0=0.

Indeed horizontal nonnegativity immediately after each face requires H_r≥I_r; vertical nonnegativity immediately before requires H_r≤sum of vertical shares of earlier faces. Along the southeast runs the horizontal coordinate increases and vertical coordinate decreases, so those are all constraints. If H_r coincide, the faces are simply consecutive in their specified order. At the endpoint the coordinate sums exactly cancel. These constraints force i_1=H_1=0 and i_q=W,H_q=L. Conversely the specified data determine every run length and hence one unique word. At least one word exists: choose i_r=W/2 for all interior r, and choose integer H_r in the corresponding nonempty intervals. Evenness of W guarantees integer splits.

Since the sum of all face degrees of a length-N word is 2N=qK, the partition function as a polynomial in a_K has degree at most q. Its degree-q coefficient is precisely the number of the displayed words: q faces of degree K leave no room for any other positive-degree face. Conditional on attaining degree q every word has exactly the same mass a_K^q. Thus as a_K→∞ with all other relevant weights fixed, the event of exactly q degree-K faces tends to probability one, and within it the uniform data law is exact. This finite argument uses no stochastic asymptotics.

## Continuum limit of the uniform sector at fixed q

For q=2 the sector is the single word in the companion note and its interior contour is (t,1−t). Suppose q≥3. Divide all i_r,H_r by W and denote the rescaled variables u_r,h_r. Their exact admissible set is the mesh 1/W grid of the bounded convex polytope

    u_1=0,u_q=1, h_1=0,h_q=q/2,
    0≤u_r≤1, Σ_r u_r=q/2,
    h_r nondecreasing,
    U_r≤h_r≤(r−1)−U_(r−1), U_r=Σ_(a≤r)u_a.

Eliminate u_(q−1) using the sum constraint. The remaining independent coordinates consist of q−3 interior u values and q−2 interior h values (dimension 2q−5); the lattice is a full rectangular mesh in these coordinates because qW/2 is integral. The polytope has positive volume in that affine dimension: put all interior u_r=1/2. For each 2≤r≤q−1 the lower h bound then equals (r−1)/2 and upper equals r/2. Pick h_r strictly inside those intervals in strictly increasing order. This gives strict inequalities for all genuine interior constraints in those coordinates; small perturbations remain feasible. The boundary is contained in finitely many affine hyperplanes and has zero measure. Ordinary Riemann sums therefore imply weak convergence of the uniform discrete data to normalized Lebesgue measure on this explicit polytope (constant Jacobian if using intrinsic affine Lebesgue measure instead).

The face jump time converges to t_r=2h_r/q, because the rth face occurs at step H_r+r. Every interior jump time is strictly between zero and one, and different from every other interior time, almost surely under the continuous polytope law; equality conditions and endpoints are zero-measure hyperplanes. At a fixed interior time t not a jump, the linearly rescaled contour converges to

    X(t)=t−(2/q) Σ_(r:t_r≤t) u_r,
    Y(t)=(2/q) Σ_(r:t_r≤t) (1−u_r)−t.

This follows directly from counting southeast moves (difference from the full time index at most q) and face increments W/N→2/q. The right-continuous step interpolation converges in distribution in the Skorokhod J1 topology on each closed compact interval strictly inside (0,1), since there are finitely many jump times, their ordering is preserved and converges, and the between-jump parts have uniformly vanishing time-discretization error. The endpoints of any such deterministic interval are almost surely not among the random interior jump times. This jump-topology assertion is made for the step path, not the continuous linear interpolation (which cannot converge to a jump path in J1). The finite-dimensional convergence at deterministic interior times holds for either interpolation.

In particular for q=3 there is exactly one random internal jump: u_2=1/2 and h_2 uniform on [1/2,1], so its time is uniform on [1/3,2/3]. For any q, each face degree is K=(2/q)N and there are no additional faces in the sector.

## Single fixed law containing every q sector

Choose a deterministic integer sequence q_j≥2 in which each q≥2 occurs infinitely often. Repeat the companion induction, now choosing an even spike K_j>2M_(j−1) and N_j=q_j K_j/2. With all earlier spikes fixed and future weights still the base a_k=exp(−k²), choose a_(K_j)≥exp(K_j²) so large that its polynomial degree-q_j sector has probability at least 1−2^(−j) at length N_j. Conditional on that event its law is exactly the uniform sector just analyzed. Then temporarily keep only the first j spikes and choose M_j>N_j so large that the credited finite-moment KMSW theorem gives the companion note's Brownian and macroscopic-vanishing subsequence, with variance normalization b_j. All future spikes are at indices above 2M_j, and cannot change either earlier law because the total face degree is 2N. The final single law is strictly positive at every k, and has radius zero because each spike ≥exp(K_j²).

For any fixed q, the N_j with q_j=q give the sector limit above since K_j→∞ and the exceptional probability goes to zero. Brownian subsequence M_j persists. The q=2 subsequence and the Brownian subsequence still give the no-nontrivial-deterministic-normalization conclusion of the companion theorem. More than just existence of multiple asymptotic exponents is shown: along every fixed finite-q subsequence all giant-face degrees, jump counts, and the law of their normalized placements are explicitly identified for the same fixed sequence of weights.

This is a fully written combinatorial consequence of exact quadrant constraints, elementary lattice-polytope Riemann summation, and the credited standard finite-variance KMSW theorem for the intermediary Brownian subsequence. The arbitrary-weight classification remains open, and the principal theorem is not claimed Lean verified or externally peer reviewed.
