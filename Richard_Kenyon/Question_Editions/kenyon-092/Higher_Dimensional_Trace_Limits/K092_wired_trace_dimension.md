# K092: subsequential wired compact-trace law and dimension at most two in dimension three

**Scope:** finite nearest-neighbor mesh vertex domains inside a fixed bounded region of R³, spacing h, absorbing exterior root, fixed smooth real one-form A with bounded C¹ norm in a fixed neighborhood of the closure. The reviewed K092_3D_magnetic_small_cycles.md gives a uniform O(epsilon) bound on the expected count of cycles of diameter <=epsilon. The present addition proves tightness of the entire finite multiset of compact connected cycle traces, noncollapse in every subsequential limit, and upper Minkowski/Hausdorff dimension at most 2 for their union. It does not prove that the limits are simple curves, exclude coincidence of different limiting traces, identify a unique limit, or resolve the free torus count bound. It is partial progress toward source §6 item 7, arXiv:1211.6974.

## 1. Uniform higher holonomy moments for killed walk bridges

Work in lattice units with L=O(1/h) an enclosing cube side (constants below tolerate fixed multiples); take L>=1. A killed walk in G has return kernel bounded by C t^(-3/2) exp(-ct/L²) for t>=2, by domination by the killed enclosing cube and its spectral gap. This is the same proof as the local-box step in the earlier K092 note.

Root a walk at x. Subtract constant A(hx) from the form; on a closed walk its integral is unchanged. Stop on exiting G, and split centered edge increments into martingale difference and predictable drift. For every integer q>=1,

    E_x |centered integral to min(t,tau_G)|^{2q}
    <= C_q h^{4q}(t+1)^{2q}.

Indeed the drift has pointwise magnitude O(h²) per step by opposite-neighbor cancellation. Each martingale increment is bounded by Ch²(|X_j-x|+1) before stopping. The discrete Burkholder-Davis-Gundy inequality bounds its 2q moment by C_q times the q-th moment of the sum of squares of increments. By convexity this is at most C_q h^{4q} t^{q-1} sum_{j<t} E(|X_j-x|+1)^{2q}. Unrestricted walk moments satisfy the last expectation <=C_q(j+1)^q by the standard subgaussian maximal estimates, hence the sum gives O(h^{4q}t^{2q}). The stopped indicator can only improve this bound. The same drift estimate gives the claim. Here the uniform C¹ extension bound is used on every step and the constant form uses the starting root.

On a returning path split the integral into two halves, use |a+b|^{2q}<=2^{2q-1}(|a|^{2q}+|b|^{2q}), and reverse paths for the second half; the constant gauge remains the same on reversal because both ends are x. Multiply the first-half walk estimate by the maximum killed return kernel for the remaining half. Summing the rooted bounds over O(L³) sites gives

    sum_x E_x[|theta|^{2q}; return at t, tau_G>t]
       <= C_q L³ h^{4q} t^{2q-3/2} exp(-ct/L²),  (t>=2).      (A)

The t=1 loop mass is zero. Here theta is the closed walk line integral, without taking it modulo 2pi.

## 2. Uniform total cycle count

For the scalar killed Green G_G the exact finite quadratic identity of the prior note on the entire domain states

    sum_gamma theta_gamma² det G_G[Vgamma] = (1/2) sum_loop m(l) theta_l².

It follows from the s² expansion of magnetic determinant at sA; only one cycle contributes there, and scalar determinant of the complement pins it. Magnetic-vs-scalar comparison in the prior note bounds actual cycle occurrence P(gamma)<=alpha(gamma) det G_G[Vgamma]<=theta_gamma² det G_G[Vgamma].

Thus E total cycles <= half the loop square mass. By (A) with q=1 and rooted loop weight 1/t, this is at most C L³ h⁴ sum_{t>=2}t^(-1/2) exp(-ct/L²)=C h⁴ L⁴=O(1).

## 3. Hitting a small ball: explicit moment/capacity estimate

For a physical ball of radius r>=h let E be its lattice vertex set, R=ceil(r/h). Assume r bounded by a sufficiently small fixed constant, so R<=C L. Subtract the above exact scalar quadratic identities on G and G minus E. For any cycle avoiding E, its Green principal minor decreases when E is removed, by inverse compression (Schur complement); all theta_gamma² are nonnegative. Thus the difference of the two left sides dominates the sum of the weighted scalar cycle terms for cycles meeting E. On the right the common random-walk loops cancel precisely. With the scalar comparison we obtain

    E[# magnetic cycles meeting E] <= (1/2) sum_{l visits E} m(l) theta_l².    (B)

For simple cubic walks in three dimensions the bridge-splitting/occupation argument of the earlier K092 review gives

    sum_x P_x(return at t, visits E, tau_G>t)
       <= C t^(-3/2) R (t+R²).                              (C)

It suffices to drop killing in this bound. Split the return at half time and reverse, then apply the unrestricted heat-kernel bound for the complementary half. The sum of unrestricted hit probabilities by time t is <=CR(t+R²): from each hit the expected occupation of an enlarged radius-O(R) cube during the next cR² steps, including its starting step, is >=c'R². Sum unrestricted occupation over all starting sites using double stochasticity; its total is at most CR³(t+R²). Divide. For odd t the return mass is zero, and small R is absorbed by constants.

Apply Holder with integer q>=2 to the rooted path sums at each t, using (A) for the 2q moment and (C) for the hit-return probability. After loop factor 1/t the RHS in (B) is at most

    C_q h⁴ L^{3/q} R^{1-1/q}
        sum_{t>=2} t^(-1/2)(t+R²)^{1-1/q} exp(-ct/(qL²)).

For t<=R² the sum is O_q(R^{3-2/q}) <= C_q L^{3-2/q}. For t>=R² compare sum to the corresponding gamma integral of t^{1/2-1/q} exp(-ct/(qL²)); this too is O_q(L^{3-2/q}). Therefore

    E[# cycles meeting radius-r ball] <= C_q r^{1-1/q},       (D)

uniformly for h<=r, since L=O(1/h), R=O(r/h). The estimate counts any cycle whose geometric interpolated trace meets the ball by enlarging the radius by at most h; constants absorb that.

## 4. Hausdorff multiset tightness and dimension of limits

In a fixed enclosing compact cube use the Hausdorff hyperspace of nonempty compact connected subsets. It is compact: the full nonempty compact hyperspace is compact and connectedness is closed under Hausdorff convergence (a putative disconnected limit has positively separated nonempty compact pieces, which separate all sufficiently close approximants). For a fixed integer m, unordered m-tuples of such sets, allowing coincidence in a limit, are compact with minimum over permutations of max Hausdorff distance. Give different m positive distance and add the empty collection. The uniform expected total count in §2 gives tightness of the laws in this countable union of compact metric spaces. Thus subsequential laws exist. The earlier O(epsilon) expected small-cycle bound, continuity of diameters within each count, and Portmanteau imply every limiting set is noncollapsed almost surely: P(any limiting diameter<epsilon)<=liminf P(any mesh diameter<epsilon)<=C epsilon. Send epsilon to zero. This establishes tightness of entire compact-trace multisets, not a claim of tightness in the stronger time-reparameterization topology of simple curves.

For a fixed radius r, cover the cube by O(r^-3) open balls of radius O(r). Let M_r be the number of these balls hit by the union of limiting traces. On a fixed count stratum, union is continuous in Hausdorff distance and the event of hitting an open ball is open; with the empty count isolated the same holds on the multiset space. Portmanteau and (D) give E M_r <= C_q r^{-(2+1/q)}. This controls the covering number of the union by those balls. Use dyadic r and Markov: for every q>=2 and eta>0, P(M_r > r^{-(2+1/q+eta)}) <= C_q r^eta, summable over dyadic r. Borel-Cantelli implies upper Minkowski (hence Hausdorff) dimension at most 2+1/q+eta. Intersect over countably many q and eta tending to zero to get

    dim_M^+(union of limiting compact cycle traces) <= 2   almost surely.

The statement covers the empty union trivially. In particular no space-filling trace or positive three-dimensional volume is present in any subsequential wired scaling limit. This bound is not claimed sharp (3D LERW has a smaller dimension); it does not prove that the sets are Jordan curves, nor identify their law.

## 5. Remaining barriers

The exact K092 question asks full higher-dimensional scaling limits. The above gives noncollapsed subsequential trace-multiset laws for wired smooth magnetic connections and a rigorous dimension restriction, not uniqueness or simple-curve tightness. A nontrivial continuum field with a nonzero chance of cycles can further be obtained if one proves a positive Brownian-loop holonomy mass lower bound and its walk-bridge convergence in this dimension; no such lower bound was needed for the compactness or dimension statements (a pure gauge has identically zero cycle weight). Free magnetic torus counts are not controlled here, since the scalar global inverse is singular and the local small-cycle estimate alone does not bound arbitrarily many large cycles. General higher-dimensional and curve-law claims remain open in this work. No end-to-end Lean result or priority claim.

## 6. Nontriviality for an explicit smooth connection

The limit need not be empty. Assume the physical region contains a small solid cylinder about a point, and use cylindrical coordinates radial r', angular arg, vertical z there. Fix scale r>0 smaller than its inscribed dimensions. Let A=(theta/(2pi)) chi(r'/r) zeta(z/r) darg, with theta=pi/3, chi smooth, zero near r'=0 and outside r'=r, equal to one on [r/4,3r/4] in physical units, and zeta smooth, equal to one for |z|<=r/2 and zero outside |z|<r. Extend by zero. This is smooth, has nonzero curvature in its transition regions, and is flat in the solid annulus U={r/3<r'<2r/3, |z|<r/3}, with holonomy exp(i theta) for winding one.

Use the local induced lattice domain U with every exterior vertex pinned. At fine mesh all edges remain in the flat plateau and away from the central axis. Local cycles of positive magnetic weight must have nonzero integer winding around the axis (zero winding has trivial holonomy). Unlike planar simple cycles they may wind more than once, but any nonzero winding requires intersection with opposite angular rays and hence diameter at least r/2 for sufficiently fine mesh.

The local probability of no cycles is det L_U/det L_U^A, with minus logarithm the positive scalar loop mass weighted by 1-cos theta_l. There is a positive uniform lower bound on the winding-one loop mass in this fixed annulus: put R=r/h, choose >=cR³ starting roots in a small three-dimensional ball near a point at radial distance R/2 and zero vertical coordinate, >=cR² even times t in [R²,2R²], and require a bridge within a strict tube about the translated horizontal circular path (well inside U). Unrestricted return probability is >=c/R³ by the 3D local central limit theorem. Conditional return bridges, rescaled by R, converge to Brownian bridges by Donsker, local CLT density comparison up to any fixed fraction of duration and reversal for endpoint tightness, as in the detailed K089 lattice tube proof. The tube event has uniformly positive probability by Brownian support and compactness of root translations and scaled durations. Each trajectory has winding one and factor 1-cos(pi/3)=1/2. Summing >=c/R³ times 1/t over these roots and times gives a strictly positive constant. Thus the local probability of at least one cycle is >=p>0 independent of sufficiently fine mesh.

For every specified cycle gamma within U, its global magnetic Green principal minor dominates the local wired magnetic minor by inverse compression (both positive-definite). Via exact cycle inclusion, the same probability comparison applies. Let X count global cycles wholly within U of positive weight. Then EX>=p. Pairwise negative indicator correlation follows from the joint inclusion formula for disjoint cycles (product alpha times the determinant of the union principal magnetic Green minor), Hadamard-Fischer, and impossibility of simultaneous intersecting distinct cycles. Therefore Var X<=EX and Paley-Zygmund (or Cauchy-Schwarz using EX²<=EX+(EX)²) gives P(X>0)>=(EX)/(1+EX)>=p/(1+p). Each counted cycle has diameter>=r/2. In every Hausdorff multiset subsequential limit of §4 the probability of a macroscopic trace of diameter>=r/2 is at least p/(1+p), since this event is closed and diameter continuous within each count. Thus the noncollapsed compact-trace law is demonstrably nonempty for this explicit smooth connection, without needing stochastic-area convergence for arbitrary A. General nonflat A nontriviality, simple curve topology and uniqueness still remain unproved here.

## 7. Higher-dimensional microscopic obstruction at and above dimension four

There is an exact counterpoint to the three-dimensional noncollapse theorem. In dimension d>=4 consider the nearest-neighbor mesh graph containing every vertex and edge of some fixed interior physical box on which a coordinate curl component of a fixed smooth real form A is bounded away from zero. Other geometry can be arbitrary in a bounded region or the free periodic torus. Assume the magnetic Laplacian invertible (automatically wired, or for a connected free graph with such nontrivial plaquette holonomy at sufficiently fine mesh).

Choose vertex-disjoint elementary unit lattice plaquettes in the corresponding coordinate plane, at a fixed-spacing sublattice of sites within a smaller box. There are at least c h^{-d} such plaquettes for small h. Stokes' theorem gives their real holonomy angle theta=integral_plaquette dA of modulus between c h² and C h²; the lower bound uses constant sign of the bounded-away-from-zero curl. Thus their cycle weight alpha=2-2cos theta is at least c' h⁴, because theta tends uniformly to zero. The unit-conductance magnetic Laplacian satisfies 0<L^A<=4d I by the energy form and adjacency norm bound on degree 2d. Consequently G=(L^A)^(-1)>=(4d)^(-1) I and each four-vertex principal minor has determinant >=(4d)^(-4). The exact magnetic joint inclusion identity then gives P(plaquette is a CRSF component cycle)>=c_d h⁴.

Let X_h be the count of these plaquette cycles. Pairwise covariance is nonpositive by Hadamard-Fischer on the disjoint principal Green minors (the same argument works for any disjoint specified cycles), so Var X_h<=EX_h. The lower bound gives EX_h>=c h^{4-d}. For d=4, Paley-Zygmund/Cauchy-Schwarz yields P(X_h>0)>=EX_h/(1+EX_h)>=c/(1+c). Every plaquette has geometric diameter sqrt(2)h. Thus the probability of at least one microscopic collapsing cycle does not vanish, and the dimension-three no-small-cycle conclusion is false in dimension four under these local nonzero-curvature hypotheses. For d>4, EX_h→infinity and Chebyshev implies X_h→infinity in probability (indeed X_h/EX_h→1 in probability). Hence the full ensemble cannot be tight in a topology of finite multiloops with discrete component count; there is also no no-collapse law retaining every cycle. This does not exclude a renormalized point process of microscopic loops or a scaling law that deliberately discards them.

For the free torus with nonzero local curl, a nontrivial plaquette holonomy exp(i theta)≠1 rules out a nonzero parallel mesh section on the connected torus, hence ensures magnetic invertibility at small h. No scaled gap or loop-erased-walk result is needed for this obstruction. It identifies a genuine threshold between three-dimensional smooth magnetic no-collapse and dimensions four and higher. The question of scaling limits with suitably modified topology is not thereby answered.

AI disclosure: AI-assisted supplementary written proof; the principal analytic and probabilistic inequalities are not end-to-end Lean verified.
