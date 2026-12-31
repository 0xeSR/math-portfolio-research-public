# K064 — source-level audit and obstruction to convex diffusive occupation limits

**Status:** The stretched-marked-edge identity in `K064_pair_distance_excluded_region_law.md` passes independent source and proof review. A further conditional scaling exclusion follows: no full-sequence diffusive occupation limit having an almost surely compact convex essential support of positive area can coexist with a uniformly square-root bound on expected diameter. This is **not** an unconditional determination of either diameter and does not promote the original Q3 to complete.

## 1. Source verification of the pair law

Kenyon–Winkler, *Branched Polymers*, arXiv:0709.2325v1, §2.4 printed pp.7–8 (PDF pages 7–8, zero-indexed 6–7), https://arxiv.org/pdf/0709.2325v1#page=7, explicitly allow arbitrary positive real edge lengths in a fixed simple graph and state that angular volume is independent of these lengths even without triangle inequalities. Their Theorem 5 specializes in the complete graph to the total normalized angular volume `(n−1)!`. Thus increasing only one distance constraint is legitimate, even to a length larger than any unit-step tree path.

For any tree, the equality of an extra nonedge distance to its assigned positive length is a zero-measure event: its square is a nonconstant real analytic function of the independent tree angles because the path has at least two positive edges. Hence strict and weak nonedge inequalities differ only on a null set. In the stretched-edge sector, deletion of the marked edge gives two independent ordinary shape measures and one free normalized angle. The coefficient for sizes i+j=n is exactly
`
binom(n−2,i−1)(i−1)!(j−1)!/(n−1)! = 1/(n−1).
`
At r=1, the root/root contact is excluded by the open disk convention and any other cross-pair exact distance-one condition has measure zero by separate rotations. The right limit r↓1 is therefore valid. For r<1, the root/root exclusion already covers r. Layer cake then gives every positive radial moment with the stated normalization. No issue was found.

## 2. Conditional theorem

Let μ_m be the empirical probability measure of the m centers of a uniformly sampled ordinary planar unit-contact polymer, translated to its centroid and divided spatially by √m. Assume

(i) μ_m converges in law, weakly as a measure, along the full integer sequence to a random probability measure μ;
(ii) sup_m E[D_m]/√m < ∞, where D_m is the center diameter;
(iii) the essential support of μ's area density is almost surely a compact convex body K with nonempty interior.

Then these assumptions are incompatible.

Packing gives every weak subsequential occupation law a bounded area density: the measures obtained by spreading each center uniformly over its disjoint scaled disk of radius 1/(2√m) have common density bound 4/π and the same weak limits. Under (iii), the density is positive almost everywhere on K in the following sense needed below: assume that its positive-density set agrees with K up to a null set. (If “essential support” is interpreted as the closure of the positive-density set rather than the set itself, replace (iii) by this stronger explicit formulation. No claim is made for arbitrary perforated convex hulls.) The support diameter has finite mean by (ii) and lower semicontinuity. Its perimeter is at most π times its diameter.

Write F_m(r)=P(R_m≤r) for the distance between two uniformly specified distinct labels. For every r>0, the exact pair law gives
`
F_n(√n r) = (1/(n−1)) Σ_{i+j=n}
             P(independent rooted i,j polymers, root difference √n r e_1, do not overlap).
`
Isotropy allows us to integrate over a two-dimensional shift x in the disk B(0,r):
`
(1/(πr²))∫_{|x|≤r} F_n(√n |x|) dx
 = average_{i+j=n} E[1_{no overlap at shift x√n}],
`
where x is uniform on B(0,r).

We prove that any limiting right side is o(r²), whereas the limiting left side is at least a positive constant times r².

### 2a. Passing nonoverlap to the continuum requires actual overlap control

The weak convergence of point measures alone does not imply that the microscopic hard disks intersect wherever two limiting densities overlap. Independent global rotations repair this gap in the integrated statement.

Let f_m,g_l denote the area indicators of the collections of disks after scaling both by 1/√n, and centering each at its centroid, with m/n→z∈(0,1), l/n→1−z. Their area masses are πm/(4n), πl/(4n); they are bounded by one. The limiting densities f,g are (πz/4) times the density of the pushforward of μ by scaling √z, and similarly for 1−z. This statement follows from the exact disk-spreading equality and weak convergence. Both limiting densities are bounded by one.

For independently uniform relative rotation R, put h_m^R(t)=∫ f_m(u) g_l(R^{-1}(u−t))du; define h^R from f,g similarly. Nonoverlap at a translation t is equivalent to h_m^R(t)=0 (overlap of disk interiors is equivalent to positive lens area). We claim h_m^R converges to h^R in probability in L²(dt dR) along a coupling yielding weak measure convergence.

Here is a useful uniform Fourier estimate. If b is supported on B(0,L), then for s≥2,
`
∫_{S¹} |b̂(sθ)|² dθ ≤ (C_L/s) ||b||²_{L²}.
`
Indeed integrate the elementary one-dimensional Sobolev trace inequality over θ on the radial interval (s−1,s+1). There ds dθ ≤ (s−1)^{-1}dk; the radial derivative of b̂ is bounded pointwise by its full gradient. Plancherel bounds the shell integrals of |b̂|² and |∇b̂|² by C (1+L²)||b||². Therefore, for a,b supported on B(0,L), the L²(dt dR) Fourier tail at frequencies |ξ|>M of a*rotated-reflection(b) is bounded by
`
C_L M^{-1} ||a||²_2 ||b||²_2.
`
The uniform Fourier convergence on each compact frequency disk follows directly from weak convergence for bounded support (pointwise by continuous Fourier test functions, with dominated convergence sufficient). The high-frequency bound gives the L² claim for bounded supports. General tight supports can be handled by truncating spatially at a large radius L; Young's inequality controls the L² difference of convolutions by the L¹ tail masses times the bounded L² norm of the other density. Uniform expected diameters in (ii) give tight supports, and weak limits have tight supports too. Equivalently, take any subsequence, couple the occupation laws by Skorokhod, truncate at a large deterministic radius with null limiting boundary measure, pass low/high frequencies as above, and send the truncation radius to infinity. The uniform density and mass bounds ensure all error bounds remain integrable.

Conditional on the shapes and R, two uniformly chosen actual roots a_m,b_l have the respective empirical point distributions. Their scaled root positions converge jointly in law to independent sampled roots a,b from the limiting scaled occupation probabilities. The extra shift x uniform in B(0,r), independent, ensures that the conditional translation t_m=a_m−R b_l+x has area density ≤1/(πr²). Consequently the L² convergence of h_m^R implies h_m^R(t_m)−h^R(t_m)→0 in probability (Chebyshev, integrating over roots, shifts and rotations). Translations and rotations of L² functions are continuous in L², so h^R(t) is jointly continuous in t,R for fixed f,g. On a weak-convergence coupling of roots this gives h_m^R(t_m)→h^R(t) in probability. Since h_m^R≥0, the limsup of no-overlap probability is at most P(h^R(t)=0). No equality at zero is assumed.

To pass the uniformly averaged integer splits, couple i=floor((n−1)Z)+1 with Z uniform on (0,1); then i/n→Z, and because i,n−i both tend to infinity for each fixed Z, full-sequence convergence ensures the corresponding independent scaled shape laws converge. Apply the preceding argument conditionally at each z and bounded reverse Fatou. We obtain the upper bound
`
limsup_n (1/(πr²))∫_{|x|≤r} F_n(√n |x|) dx
 ≤ ∫_0^1 E[P(h^R(a−Rb+x)=0 | f,g)] dz.
`
The right side describes no positive-area overlap of the convex supports K_z=√z K and R L_{1−z}=√(1−z) R L after the root difference and external shift. Here K,L are independent support laws of μ.

### 2b. Two-root convex boundary estimate with random rotations

For two fixed compact convex bodies A,B with interior, two roots a∈A,b∈B from area densities bounded M_A,M_B, and independent uniform relative rotation R, suppose A−a and R(B−b)+x have disjoint interiors, |x|≤r. If a is at distance greater than r from ∂A, then x lies strictly in A−a, and is a point of R(B−b)+x bearing arbitrarily near interior points. Thus the interiors meet. Similarly if b has interior distance greater than r from ∂B the interiors meet. Thus both roots must lie in their inner boundary r-strips.

For convex bodies these strip area measures divided by r converge weakly as r↓0 to perimeter measure on the boundary. One proof is the coarea formula for inner distance: the inner parallel convex bodies A_{−s} converge in Hausdorff distance to A as s↓0, and their boundary arclength measures converge weakly by the standard convex perimeter continuity applied on boundary arcs; coarea then integrates these measures over s∈(0,r). Also strip area ≤r Per(A), since the perimeter of inner parallel bodies never exceeds Per(A). For the weak convergence assertion more explicitly, the inner boundary arclength measures (as Radon measures on the plane) converge weakly under Hausdorff convergence of planar convex bodies with nonempty interior: project their boundaries radially from a fixed interior point on S¹. Radial functions converge uniformly; the corresponding parametrizations have uniformly bounded Lipschitz constants, and total arclength converges by Cauchy's perimeter formula. Arc-length measure convergence follows by the usual lower semicontinuity of length on each interval and equality of the total limiting mass. This establishes the claimed strip limit without a smoothness hypothesis.

Let x vary with |x|≤r. For any sequences r_k↓0, roots a_k→a, b_k→b, rotations R_k→R, and |x_k|≤r_k, if the shifted bodies have disjoint interiors then their limit anchored bodies A−a and R(B−b) have disjoint interiors: if the limiting interiors met, an interior point with positive margin persists under small rigid motions. At perimeter-almost every a,b the outward supporting normal is unique; two such convex bodies containing the common anchored origin can have disjoint interiors only if their outward normals there are opposite (weak separating hyperplane through the common origin). For fixed normals, this holds for a Haar-null set of R. Thus the compact set of limiting triples (a,b,R) with disjoint interiors has zero product perimeter × perimeter × Haar measure; points with nonunique normals also have zero perimeter measure. Weak convergence of the scaled strip measures, portmanteau, and compactness imply
`
sup_{|x|≤r} P(no interior overlap) = o(r²)
`
for the given pair A,B. Indeed use the upper semicontinuity of the closed disjointness event under x→0; a uniform sup follows via any maximizing sequence, and root densities can be upper bounded by M_A,M_B throughout. Quantitatively for every r,
`
P(no interior overlap) ≤ M_A M_B r² Per(A)Per(B).
`

Returning to the scaled independent K_z,L_{1−z}, the probability density bounds are M_A=4/(π z), M_B=4/(π(1−z)), their perimeters are √z Per(K) and √(1−z) Per(L). Dividing by r² gives a dominating random function
`
(16/π²) Per(K)Per(L)/√(z(1−z)).
`
It is integrable over independent bodies and z because the perimeter mean is finite by (ii), and ∫_0^1 dz/√(z(1−z))=π. Dominated convergence proves the integrated right side is o(r²).

### 2c. The limiting pair law cannot satisfy that small-radius estimate

The limiting within-polymer distance law is the distribution of |X−Y| for two independent roots drawn conditionally from μ. (Sampling distinct labels rather than independently changes the law by at most 1/n.) The limit of the averaged left side equals E[(1−|X−Y|²/r²)_+], because integrating the indicator over the disk x gives exactly this bounded continuous function. It is at least (3/4)P(|X−Y|≤r/2).

Every compactly supported probability measure has a uniform order-r² lower bound on this latter probability for sufficiently small r. Since by (ii) its support fits inside a ball of radius M with some fixed positive probability, on that event partition a containing square into squares of diameter ≤r/2. Their number is ≤C(M/r)^2 and the sum of squared masses is ≥1/number by Cauchy–Schwarz. Hence the averaged pair probability is ≥c r² for all sufficiently small r. This contradicts o(r²) from 2b. QED.

**Limitations.** The result rules out a class of natural compact diffusive scaling pictures. It does not rule out an occupation limit with nonconvex or perforated positive-density set, lack of a full-sequence limit, or rare tails with mean diameter beyond the imposed bound. Consequently it is not a proof of superdiffusive diameter and gives no numerical asymptotic exponent. No novelty or end-to-end Lean claim.

## 3. Extension to arbitrary finite-perimeter positive-density sets

The convexity assumption can be dropped if the random set A={dμ/dx>0} has finite expected perimeter in the sense of Caccioppoli sets. Compact essential support follows if expected diameter is bounded as in (ii); only the finite expected perimeter substitutes for (iii). The proof changes only §2b and is more robust for perforated sets.

For a.e. roots a∈A,b∈B, if the overlap convolution has value zero at t=a−Rb+x, then a+x is outside A and b−R^{-1}x is outside B up to null sets. To be precise, fix the convention A−a and R(B−b)+x. If both b and a+x are density-one points of their respective positive-density sets, the two supports possess a common density-one point at a+x in the unrooted placement, hence overlap in positive area, contradiction. Likewise for a and b−R^{-1}x. Since roots have absolutely continuous densities and shifting preserves Lebesgue null sets, exceptional roots have zero probability for each fixed x,R. No implication about topological interiors is needed.

For any finite-perimeter set A and fixed unit vector e, the positive exit measure
`
q_{A,r,e}(da)=r^{-1}(1_A(a)−1_A(a+r e))_+ da
`
converges weakly to (ν_A·e)_+ times H¹ on its reduced boundary ∂*A, and has total mass ≤Per(A). This is the standard directional BV difference-quotient theorem, which can also be seen by slicing the set along lines parallel to e: almost every section is a finite-perimeter subset of the line, hence a union of intervals with finitely many endpoints; the difference quotients localize at directional outgoing endpoints. Dominated convergence over perpendicular slices is justified by the number of endpoints, whose integral is the directional variation. The same proof works for e of length at most one, with the obvious homogeneous factor. Moreover, for varying e_r→e, the total variation difference of those exit measures is bounded by |e_r−e|Per(A), by the BV translation bound.

For each pair of bounded finite-perimeter sets with densities positive a.e. on them, fix x=r e, relative rotation R. The probability of zero overlap is bounded above by M_A M_B r² times the mass assigned by q_{A,r,e} × q_{B,r,−R^{-1}e} to the event h^R(a−Rb+x)=0. As the nonnegative convolution h^R(t)=∫f(u)g_R(u−t)du is continuous (translation in L²), the event h^R(a−Rb+x)=0 is closed at the limit x→0; portmanteau bounds the limsup mass by the corresponding product of limiting directional reduced-boundary measures on h^R(a−Rb)=0.

At reduced-boundary points a,b, the rescaled sets about their roots converge in local area to their tangent halfplanes. If the outward normals ν_A(a), Rν_B(b) are not opposite, those two inward halfplanes overlap in a sector of strictly positive area in the unit ball. The convergence in local area means the actual two anchored supports intersect in positive area in all sufficiently small balls. Since both area densities are positive a.e. on their respective sets, this entails h^R(a−Rb)>0. Thus the only possible reduced-boundary pairs in its zero set have opposite normals. For fixed a,b the opposite-normal equality holds on a Haar-null subset of rotations; Fubini shows it has zero product perimeter measure for almost every relative rotation. For all rotations the scaled bound is ≤M_A M_B Per(A)Per(B). Dominated convergence gives o(r²) averaged over R. If |x|≤r rather than x=r e, the same result is uniform in x by the varying-direction BV estimate and compactness of the unit disk. Alternatively, write x=r v with v uniform in the disk and directly apply dominated convergence for each fixed v.

The integrable bounds over splitting ratio z and independent random sets are exactly the previous ones, now with E Per(A)<∞ as an explicit hypothesis. Hence §§2a and 2c still contradict. This extension rules out diffusive occupation limits whose positive-density sets have finite expected perimeter, without convexity or a smooth boundary. It remains conditional: a compact occupation limit can in principle have infinite perimeter or fail convergence. A proof that such finite expected perimeter must hold under a square-root diameter bound is still missing.
