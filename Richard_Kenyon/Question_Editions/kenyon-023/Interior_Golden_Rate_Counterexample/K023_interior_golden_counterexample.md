# K023: a strictly interior self-similar square-tiling counterexample to the unrestricted individual golden-rate bound

## Exact result and source scope

Richard Kenyon, *Tiling a rectangle with the fewest squares*, [arXiv:math/9411215v1](https://arxiv.org/pdf/math/9411215v1), §4 after Theorem 2 (PDF p.6), asks to optimize similar shrinking-corner algorithms, suggesting the golden squared factor (3−√5)/2 as a lower bound. His construction concerns uniform rates over input aspect ratios and confines residuals to a corner. This note **does not disprove that uniform corner-algorithm conjecture**. It disproves a stronger possible interpretation, namely that the golden factor is a lower bound on the area decay attainable for any single irrational rectangle by arbitrary successive square placements when the residual may lie in the interior. Previously supplied K023 golden lower proofs for fixed-corner endpoints, and the new proof for arbitrary boundary-attached residuals, remain valid and explain why this distinction is essential.

Let
    Q=248764662247,
    A=144924245989, B=131518484438, C=−201254839198,
and let r∈(0,1) be the positive root of A r²+B r+C=0. This root is irrational. There is an exact tiling of the r×1 rectangle by 53 positive-area squares and one *strictly interior* rectangle whose side lengths are rα and α, where

    α = 1/(Q+A r),       0<α<1/Q<φ^(−53),
    φ=(1+√5)/2.

The interior rectangle has the same aspect as the outer rectangle and can therefore be recursively filled by scaled copies of the same 53-square layout. This gives an infinite square-placement sequence with a geometric overall-prefactor decay rate

    λ=α^(2/53)<Q^(−2/53)≈0.371510<φ^(−2).

After rotation and uniform dilation the initial ratio is x=1/r>1 as in Kenyon's theorem. The tiling remains in the original orientation under recursive scaling after that one initial rotation. No zero-area squares are required. At every completed macro, the only untiled component is a rectangle strictly inside the original outer boundary. This explicitly avoids the earlier golden lower theorem's boundary-attachment/localization assumption. It does not determine the best uniform decay rate over all irrational inputs, nor an optimal rate within arbitrary interior-residual algorithms.

The exact self-contained certificate verify_K023_interior_golden_counterexample.py uses only Python's standard library. It solves and independently rechecks rational network equations, evaluates all geometric coordinates in Q(r) as rational pairs, checks a connected planar rotation system, exact Kirchhoff flows and all dual-face stream increments, proves the 53-square and one interior rectangle geometry, checks every pair for disjoint interiors and the exact total area, and verifies the strict golden comparison by integer powers. Exact coordinates and the check log are supplied directly. No principal Lean proof and no external literature-priority claim are made.

## 1. A fixed plane network and a special variable edge

Take the three rows of a 3×11 rectangular lattice with vertices (i,j), i=0,...,10, j=0,1,2. Each horizontal nearest-neighbor edge (30 in total) and each vertical nearest-neighbor edge (22 in total) is a unit-conductance resistor. Use the upper-left vertex s=(0,0) and lower-left vertex t=(0,2) as terminals, setting their voltages 1 and 0. Add one unit edge parallel to the top-middle vertical edge at the far end i=10 (draw it to the east of that edge). This is a plane unit network H with 53 edges. Its sole subsequently variable edge will join u=(0,1) and v=(1,1), parallel to the middle-row horizontal edge, drawn slightly above it inside an adjacent bounded face. The terminals are cofacial on the west boundary, and we may join them with an exterior reference edge disjoint from the network.

Denote by D the reduced Dirichlet Laplacian of H on V(H) excluding s,t; it is symmetric positive definite because H is connected. Let y=D^(-1)c where c records unit edges to s, so y is the voltage vector at all internal vertices with the specified boundary values. Let z=D^(-1)(e_u−e_v). Then

    Δ=y_u−y_v = −1/Q,
    C0 = effective conductance of H between s,t = 201254839198/Q,
    R = z_u−z_v = 144924245989/Q.

These three exact rational computations need no floating point. The certificate forms the 31×31 integer Laplacian, solves the two rational systems by Gauss–Jordan elimination, re-multiplies the original matrices to check every row, and tests the three output fractions. Positive definiteness supplies uniqueness; no stability or numerical residual assumption is used.

## 2. Exact aspect fixed-point and scale

Give the special edge conductance r′>0. With Δ as above, the internal voltage solution changes from y to

    y(r′)=y−[r′Δ/(1+r′R)] z.

This follows directly by substituting in the rank-one updated system (D+r′ww^T)y(r′)=c, w=e_u−e_v. Its voltage gap across the special edge is therefore Δ/(1+r′R). The effective conductance of the whole two-terminal network becomes

    F(r′)=C0+r′Δ²/(1+r′R).

For completeness, since the unit-boundary potential minimizes energy, adding the edge changes minimized energy by exactly r′Δ²/(1+r′R): write y(r′)−y=−βz, β=r′Δ/(1+r′R); the old energy gains β² z^T D z=β²R by harmonicity, while the new edge adds r′Δ²/(1+r′R)². Summing gives the displayed F.

A variable edge has horizontal tile width equal to its current magnitude and vertical height equal to its voltage drop, hence tile width/height ratio r′. Since outer width/height at unit terminal voltage is F(r′), the tile has exactly the original aspect precisely at F(r′)=r′. Rearranging,

    R r′² + (1−C0R−Δ²)r′ − C0=0.

Substituting the checked rational values and multiplying by Q gives A r′²+B r′+C=0 above. A>0, B>0, C<0 and A+B+C>0, so one unique positive root r lies strictly between 0 and 1. Its discriminant is

    B²−4AC=133963935038498814083132
           =366010840056²−4,

strictly between 366010840055² and 366010840056², hence not a square: r is irrational. The variable edge has strictly positive height α=|Δ|/(1+rR)=1/(Q+Ar) and width rα. In particular α<1/Q. Since φ<13/8 and the exact integer comparison

    13^53 < 248764662247 · 8^53

holds, 1/Q<φ^(−53). This proves the desired strictly faster scale without decimal approximations.

## 3. Planar network-to-tiling and direct geometry certificate

We use the standard electrical tiling correspondence with one positive nonunit conductance. Its orientation conventions are important: voltages are vertical coordinates, currents are horizontal lengths, and conductance is width divided by height, not the reciprocal.

To also furnish an independent direct construction for this exact network, label each oriented dart by its unit/special/reference edge and direction. Assign counterclockwise outgoing directions in the usual grid embedding: east 0°, north 90°, west 180°, south 270°. For the additional far right parallel edge, use outgoing angles 275° at the top vertex and 85° at the middle vertex; for the special near middle horizontal parallel edge use 5° at its left endpoint and 175° at its right. For the exterior reference s→t on the west, use 225° at s and 135° at t. Only the cyclic order matters. This is an explicit connected planar rotation system; tracing each dart's left face via the clockwise successor of its reverse at the head gives exactly Euler's sphere count. It agrees with the concrete drawing of the two parallel edges slightly offset and the exterior reference routed west of the grid. There is no geometric edge crossing.

Set p_s=1, p_t=0, compute all other p from the exact rank-one formula. On each physical edge oriented a→b assign signed current I=c_e(p_a−p_b), c_e=1 or r, and on the reference s→t assign I=−r. The latter balances the original network source current since F(r)=r. All primal vertex divergences vanish. Define the horizontal coordinate X on each face by the edge relation

    X_right − X_left = I

for that oriented edge (left/right in the planar embedding). Start X_right(ref)=0, X_left(ref)=r. The script traverses the dual and checks every one of these relations, including cycles, using exact rational-pair arithmetic. Thus for every physical edge a→b assign the closed axis-parallel rectangle

    [min(X_left,X_right),max(X_left,X_right)] ×
    [min(p_a,p_b),max(p_a,p_b)].

The unit-conductance edges have equal positive width and height, while the special edge has width rα and height α. The exact checker verifies all of the following directly (the usual correspondence can alternatively prove these properties by sweeping generic horizontal levels):
- all 54 rectangles lie inside [0,r]×[0,1];
- all are strictly positive area;
- for every pair, the interiors are disjoint (one interval axis is disjoint in interiors);
- their exact total area is r;
- the special rectangle is strictly inside in **both** coordinate directions, with neither side on any exterior boundary.

To verify inequalities involving r, represent each algebraic number as a+b r with a,b rational and reduce via r²=(−B/A)r−C/A. For b≠0, determine the sign by comparing r to x=−a/b. If x≤0 or x≥1 the sign is immediate; otherwise the polynomial A x²+B x+C is strictly increasing with root r, so its exact rational sign determines the comparison. Because r is irrational, equality occurs only for a=b=0. Every geometry test is exact. A finite union of closed axis-aligned rectangles with disjoint interiors and total area equal to the containing rectangle covers it: a missing point in the interior would have an open neighborhood of positive missing area, and boundary coverage follows by closure. Thus this is a genuine tiling, not merely a graph/energy argument.

The exact special rectangle coordinates (each pair denotes a+b r; despite cancellation, inequalities check exactly) are:

    x_min = 159250508503 − 196844454117 r
    x_max = −42004330695 + 51920208130 r
    y_min = −42004330694 + 51920208129 r
    y_max = 75241847115 − 93004037860 r.

The differences check x_max−x_min=rα and y_max−y_min=α, and the strict interior checks above pass. All individual tile coordinates are supplied in K023_interior_counterexample_coordinates.json.

## 4. Infinite placements and exact geometric rate

Place all 53 squares in the finite tiling (any order). The residual special rectangle is a scaled translation of the initial rectangle, by factor α. Repeat the identical pattern within that rectangle, and then recursively. These squares are disjoint in interiors and remain in the original domain. At every completed macro j=53k the remaining area is r α^(2k); if j=53k+l with 0≤l≤52, the remaining area does not exceed that of the preceding macro. Consequently with λ=α^(2/53),

    A_j ≤ r λ^(53k) ≤ r λ^(−52) λ^j.

Thus there is a finite global prefactor and a strict rate λ<φ^(−2). The claim is in the same overall-prefactor sense as prior K023 work (not a per-step multiplicative guarantee with no prefactor). The strictly interior macro residual never touches the outer boundary, so it is consistent with the new positive lower theorem for boundary-attached residuals. It also cannot satisfy its alternative two-boundary strip localization hypothesis: the nested rectangles remain inside the first strictly interior hole, a fixed positive distance from both pairs of outer edges. For a uniform rate over all starting aspect ratios, one would need constructions for every ratio; this single fixed irrational r does not supply that.

## 5. How the small current is engineered, independent of the exact instance

This explains why the certificate is not a lucky decimal near-cancellation. Before adding the asymmetric far rung, the unit network is symmetric under top/bottom reflection. Its centered voltages are exactly (a_i,0,−a_i) in each column i. The odd transverse Laplacian eigenvalue on the three-vertex row path is 1; with a_0=1/2, interior recurrence 3a_i=a_(i−1)+a_(i+1), and far endpoint a_(L−1)=2a_L, one gets a_L=1/(2 f_L) where f_0=1,f_1=2,f_k=3f_(k−1)−f_(k−2). Thus the far-end perturbation sees a voltage already suppressed at rate ρ1^(-L), ρ1=(3+√5)/2.

For a far top-to-middle dipole b=(1,−1,0), its even part is (1,−2,1)/2 (the remaining odd part invisible to all middle-row voltage differences). The even response has entries (c+d_i,c−2d_i,c+d_i), where the common mode c is constant since the injected total is zero per column; source/sink Dirichlet values at column 0 force c=−d_0. The free middle-row equation at column 0 gives d_1=4d_0; interior recurrence 5d_i=d_(i−1)+d_(i+1) and far condition 4d_L−d_(L−1)=1/2 imply

    d0=1/[2(4g_L−g_(L−1))],
    g_0=1,g_1=4,g_k=5g_(k−1)−g_(k−2).

Thus even-mode near sensor difference is 2(d_1−d_0)=6d_0, attenuated at rate ρ2^(-L), ρ2=(5+√21)/2 (transverse eigenvalue 3). Adding the unit far rung is rank-one perturbation with amplitude at most a_L, and its induced middle-left sensor gap is therefore at most 6 a_L d_0=3/[2 f_L(4g_L−g_(L−1))]. For L=10 the bound equals 1/145932050108. The exact rational network result after the extra positive denominator is stronger: 1/Q. The product of distinct odd/even attenuation rates beats the single-chain golden barrier despite only 5L+3 unit edges. Indeed ρ1ρ2>φ^5, since ρ1=φ² and ρ2>9/2>φ³=2+√5 (use √21>4 and √5<5/2). This mechanism relies on cancellation between interior modes, exactly what the boundary-current positive proof excludes.

This final explanatory section is not required by the finite exact proof. It identifies a plausible family of faster individual interior macros, but we only assert a certified irrational fixed ratio for the exact L=10 instance and no unrestricted uniform conclusion.
