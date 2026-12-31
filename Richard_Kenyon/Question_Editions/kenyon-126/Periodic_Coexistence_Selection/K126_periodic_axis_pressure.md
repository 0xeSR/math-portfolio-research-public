# K126 — exact periodic axis pressure, paired affine free shape, all residues, and critical-wall selection

This is a supplement to K126_periodic_inactive_wall.md and K126_periodic_boundary_active.md. Those proofs used finite positive transfer matrices for the axis pressures and initially stated results along fixed terminal residues. The following exact diagonal gauge and harmonic computation remove all terminal-residue dependence and give the pressures by one-dimensional rational functions. This also proves the critical free-wall deterministic limit, even at its characteristic intersection c=R(a,b)=G(a,b). The bulk-active residual shape for c<R(a,b), or c=R(a,b)<G(a,b), remains unresolved; no change to partial source classification.

## 1. Periodic gauge, arbitrary endpoint residues

Let P be a common period, γ=∏_{k=1}^P r_{k,k}, and r̄=γ^{1/P}<1. The horizontal axis factor at cell i for previous height h and increment t is

    [∏_{k=h+1}^{h+t} r_{i+k−1,k}² / r_{A+k,k}] · (1−r_{i+h+t,h+t+1}²).

(The terminal index is p_{i,1}(F+1), as in the exact factorization.) Change the denominator r_{A+k,k} to r_{A'+k,k}. The ratio of new to old success weights is α_{A+k}/α_{A'+k}; it is P-periodic with full product one. Define positive periodic g(h) by g(0)=1 and g(h+1)/g(h)=α_{A+h+1}/α_{A'+h+1}. The ratio of whole cell increments is exactly g(h+t)/g(h), with no change in the failure factor. Hence every tilted matrix K_i^{A'}(θ) is D_g^−1 K_i^A(θ) D_g (matrix rows are current residue, columns next residue). The same diagonal conjugacy holds for every i and θ, so the PF radius of the P-step product, pressure and slope statistics are independent of A modulo P. The analogous vertical result removes B residue dependence. More generally replace either endpoint denominator by the constant r̄: the ratio r_endpoint/r̄ has full product one and gives another periodic diagonal gauge. Since all residue possibilities are finite, the earlier asymptotic proofs now give the same limit across arbitrary A_n,B_n sequences without restriction on residues.

## 2. Exact harmonic evaluation of horizontal axis PF pressure

In this section write a_x=α_x² and b_k=β_k², both positive P-periodic. After the denominator gauge, a horizontal axis success at physical trial (x,k) has tilted weight u a_x b_k, where u=e^θ/r̄; a failure has weight 1−a_x b_k. To see the indexing, the current axis cell i with previous height m starts at physical trial (x,k)=(i+m,m+1). Each success raises k and x by one, leaving i unchanged. The first failure ends the increment; it raises x by one with k fixed, corresponding exactly to moving to the next cell i+1 at its updated height. Thus a transfer matrix row sums weights of all strings of successes and one terminal failure, with its output state the height residue after the successes. The matrix entries are the same as the earlier tilted K_i after the constant-denominator gauge.

Introduce a positive fugacity t for each failure. We seek positive P-periodic vectors h_x,v_k with H(x,k)=h_x v_k satisfying the backward harmonic equation

    t(1−a_x b_k) H(x+1,k) + u a_x b_k H(x+1,k+1) = H(x,k).

For a real auxiliary λ set

    v_{k+1}/v_k = (t+λ/b_k)/u,
    h_x/h_{x+1} = t+a_x λ.

Substitution gives the required equation exactly, since t(1−a_x b_k)+u a_x b_k(v_{k+1}/v_k)=t+a_x λ. The periodicity equations are

    ∏_k (t+λ/b_k)=u^P,   ∏_x(t+a_x λ)=1.

With ζ=λ/t introduce

    A(ζ)=av_x log(1+a_x ζ),    B(ζ)=av_k log(1+ζ/b_k).

Then

    t=exp(−A(ζ)),    log u=B(ζ)−A(ζ).

The function B−A is strictly increasing on ζ>−min_k b_k: every derivative term from B has form 1/(ζ+b_k), strictly greater than every term 1/(ζ+1/a_x) from A because a_x b_k<1. Both positive logarithmic arguments hold on this interval. As ζ↓−min b it tends to −∞; as ζ→∞ it tends to −av log a_x−av log b_k=−2 log r̄. The admissible tilt domain is θ<θ_+=−log r̄, exactly log u<−2log r̄, so there is a unique ζ for every such tilt, including negative ζ for sufficiently negative θ. The sign of λ=ζt is accordingly not assumed positive. All ratios t+λ/b_k and t+a_xλ are strictly positive on the stated domain, giving the periodic positive harmonic function.

The harmonic transform makes the two trial weights times H(next)/H(current) sum to one. Every residue has a strictly positive probability of failure, uniformly positive over the finite state space at fixed tilt. Hence the first failure occurs almost surely. Multiplying trial probabilities along any string gives t times its original tilted axis weight times H(final)/H(initial). Summing all increment strings until first failure therefore gives

    K_i(θ) e_{i+1}=t^−1 e_i,
    e_i(m)=H(i+m,m+1),

where e_i is a positive vector on height residues, and e_{i+P}=e_i. Iterating across P cells gives a positive eigenvector of the period transfer product with eigenvalue t^−P, necessarily the PF eigenvalue. The exact axis pressure per cell is consequently

    ℓ_x(θ)=(1/P)log ρ_x(θ)=A(ζ),
    B(ζ)−A(ζ)=θ−log r̄.

This evaluates the entire Legendre rate used in the boundary-active proof. In particular ℓ_x(θ) is independent of terminal residues and even independent of the order of each list (only averages enter). Normalize by subtracting ℓ_x(0) as before. At θ=0 write ζ_0 for the unique positive solution, since B(0)−A(0)=0 while −log r̄>0. Differentiation gives

    U_x=ℓ_x'(0)=A'(ζ_0)/(B'(ζ_0)−A'(ζ_0))
        =S(ζ_0)/(1−S(ζ_0)−T(ζ_0)),

where S(ζ)=av_x ζ a_x/(1+ζ a_x) and T(ζ)=av_k b_k/(ζ+b_k) are exactly the stationary Bernoulli product-cut slopes, because ζA'=S and ζB'=1−T.

For the vertical axis interchange a and b in the formula. At θ=0 its solution is ζ_0^{-1}: writing B_swap(1/ζ)−A_swap(1/ζ) and expanding the logarithms gives −[B(ζ)−A(ζ)]−av log a−av log b. At θ=0 the latter equals −(−log r̄)−2log r̄=−log r̄, as required. Therefore

    U_y=T(ζ_0)/(1−S(ζ_0)−T(ζ_0)).

Both pressure formulas include every periodically weighted microscopic phase, with no limit exchange or unproved stochastic stationarity assertion for the full boxed measure.

## 3. Free residual shape exactly affine

Recall the independently reviewed explicit bulk formula

    R(x,y)=inf_{z>0} [S(z)x+T(z)y]/[1−S(z)−T(z)].

It gives R(x,y)≤U_x x+U_y y by selecting z=ζ_0. Equality occurs at a strictly positive array displacement (x0,y0): choose a positive physical characteristic pair (X,Y) of the d shape satisfying X/Y=−T'(ζ_0)/S'(ζ_0), so d(X,Y)=S(ζ_0)X+T(ζ_0)Y=:h. This finite characteristic parameter uniquely minimizes the physical envelope, strictly below both endpoint values X,Y (strict derivative-ratio monotonicity). Hence x0=X−h>0, y0=Y−h>0. The inverse criterion gives R(x0,y0)=h; its defining inf at ζ_0 also equals h by algebra. For any positive x,y, subtract the excess along one axis to leave a positive multiple of this characteristic array pair. The corresponding exit in the formula for G attains exactly U_x x+U_y y. Every other exit is at most that by the preceding upper bound on R. Axes follow by continuity. Consequently

    G(x,y)=U_x x+U_y y.

The unbounded representative array converges uniformly to this plane even on the closed rectangle: axes themselves have the same linear boundary values, and interior convergence plus monotonicity and continuity supplies uniform convergence at the boundaries. The inactive and boundary-active theorems therefore give explicit phase thresholds

    G(a,b)=a U_x+b U_y,
    R(a,b)=inf_{z>0}(S(z)a+T(z)b)/(1−S(z)−T(z)),

with axis pressure and obstacle profiles computable from the displayed scalar formulas. These are independent of terminal residues and list traversal order.

## 4. Exact global upper domination under arbitrary cap

For fixed J0 in the unbounded representative, the horizontal axis law is positively associated. Indeed write its success products as Q_i(F_i)/Q_i(F_{i−1}), where Q_i(h)=∏_{k=1}^h b_i(k)>0 uses the axis success factors from the exact array factorization. Multiplying all cell factors groups into one-coordinate positive terms (including each terminal failure) on the support F_1=J0≤F_2≤…≤F_A. This support is closed under coordinatewise min and max. On a finite height truncation the weight satisfies the FKG lattice condition with equality for legal pairs, since the one-coordinate products cancel between a pair and their min/max. The finite measures are associated by FKG, and letting the truncation tend to infinity preserves association (unbounded axis normalization is finite). Same vertically; the two axes are independently sampled, and the independent physical Bernoulli field is also associated. Tensoring gives association of the joint law (use conditioning on one factor at a time, then finite approximations for the countable Bernoulli field).

The full bulk array recursion is increasing in both boundary height sequences and all Bernoulli successes, by monotonicity of φ_i,j in its input and in the Bernoulli array. Thus Lfar=F(A,B)−J0 is increasing, and the multiplicity N(L,J0) for any cap decreases in the full product partial order. In any fixed-cap representative, an increasing event A therefore satisfies

    E[1_A N] ≤ P_unbounded(A) E[N].

In particular the probability of any upper violation of the unbounded affine LLN cannot increase under the cap. Its denominator is positive; no estimate on its potentially exponentially small pressure is needed for this inequality. We obtain for the original boxed measure, uniformly including axes,

    F(i,j)/n ≤ U_x i/n+U_y j/n+o_P(1).

The representative shift J0 is at most P−1, but the total shift J may be large; this inequality is for the representative F=J0+L. For the original F=J+L, when J/n→0 the same inequality follows. At caps c≤G the shift disappearance was independently proved in the boundary-active and bulk-active slack supplements. In particular at c=G this conclusion holds without circularity: if c>R use the boundary-active critical theorem, if c=R use the pressure-gap theorem.

## 5. Critical free wall, including characteristic c=R=G

The exact rotation of all paths by (x,y)→(A+M+1−x,B+M+1−y), followed by reversing their traversal and relabeling k→M+1−k, identifies the free-endpoint model with one with periodic lists shifted/reversed. Its complementary array is F†(i,j)=M−F(A+1−i,B+1−j). The path weights match exactly under rotated weight labels; the endpoint convention is preserved. By §2 the new speeds are unchanged, because only averages of the lists enter. The same is true of R and G. At c≤G the complementary model also has J†/n→0, by the same shift results. Applying the preceding upper bound to it and rewriting on the original coordinates gives the lower bound

    F(i,j)/n ≥ c−G(a,b)+U_x i/n+U_y j/n−o_P(1)

uniformly. At the critical free wall c=G(a,b), the two affine bounds agree. This proves deterministic uniform F/n→U_x x+U_y y, and hence deterministic full physical height by projection, for every integer approximating sequence, even at the characteristic intersection G=R that was not included in the strict c>R theorem. No uncontrolled rate division at a rare cap and no fixed phase-residue assumption enter.

For c<G, the two bounds leave a strictly positive interval; they do not select a unique bulk-active residual profile. The exact pressure argument shows the global shift disappears, but other macroscopic randomness in that remaining regime is still unresolved. The primary K126 source question is therefore still partial overall.

Independent second review by the continuum lane passed the complete gauge/axis harmonic formula (including trial indices, parameter signs and failure stopping), paired affine free shape, full association argument, and critical complement selection. The separate K126_periodic_critical_bulk.md also treats every critical bulk wall c=R(a,b), including R<G.
