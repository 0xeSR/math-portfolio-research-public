# K222: all-rank bulk W-current correlations of planar multi-dimers via point splitting

## Scope and statement

The collective IPAM 2024 white paper §4.4–4.5 suggests a relationship between multi-dimer height functions, W-algebra analogues of Gaussian fields, and scaling limits of branching web interfaces. We give a rigorous **bulk correlation scaling limit** for the zero-background-charge Miura currents of type A, in every rank n≥2. It uses a specific mesoscopic point-splitting limit of lattice observables, and is intrinsic at the level of conditional web trace observables. It does NOT prove scaling limits of uncolored embedded interface geometries, simultaneous microscopic local-current scaling, a domain Markov process for branching interfaces, or the full higher-rank SLE prediction.

Main primary inputs:
* R. Kenyon, *Dominos and the Gaussian free field*, arXiv:math-ph/0002027, Theorem 1.1 and especially Proposition 3.2 (all distinct-point joint height moments), under its Temperleyan approximation hypotheses.
* D. Douglas, R. Kenyon, H. Shi, *Dimers, webs, and local systems*, arXiv:2205.05139v1, Propositions 3.2–3.4 (coloring expansion of planar multiweb traces).
* B. Cerclé, *W-algebras, Gaussian Free Fields and g-Dotsenko-Fateev integrals*, arXiv:2412.12657, Appendix B.2, formula B.6 and free-field Miura construction. We use the zero-background-charge Miura polynomials as an existing construction; no claim to invent them. We do not invoke the generic-central-charge theorem as though it applied automatically at this special charge.

Fix a smooth bounded simply connected Jordan domain U with a sequence of Temperleyan domino approximations satisfying Kenyon's theorem. Fix a conformal chart f:U→H. Sample n independent uniformly weighted dimer configurations and forget their colors, obtaining a random multiweb m with multiplicities. All lattice height observables below are evaluated at the nearest allowable lattice location in the convention of Kenyon's distinct-point result. Its normalization gives centered height covariance limit (8/π²) log |(f(p)−overline{f(q)})/(f(p)−f(q))|. Thus define normalized centered color height φ_i^ε(z)=(π/(2√2))(h_i^ε(f^−1(z))−E h_i^ε(f^−1(z))) in the chart. Define ψ_i^ε=φ_i^ε−n^−1Σ_j φ_j^ε and P_ij=δ_ij−1/n. By Kenyon and independence, at every finite list of pairwise distinct points all mixed moments with one linear relative-height factor per point converge to the Wick pairing formula for the Gaussian covariance

    E ψ_i(z) ψ_j(w) = P_ij G(z,w),
    G(z,w)=log |(z−bar(w))/(z−w)|.

This is a statement of separated joint moments, not convergence of pointwise GFF random values.

**Theorem.** For each n≥2 and each collection of pairwise distinct bulk points z_1,...,z_m in H, with current spins k_a∈{2,...,n}, the explicit lattice observables defined below satisfy

    lim_{ρ→0} lim_{δ→0} lim_{ε→0}
       E [ ∏_{a=1}^m W_{k_a,ρ,δ}^ε(z_a) ]
    = Σ_{color choices} Σ_{cross-group perfect pairings}
        (product of P_ij/(z_a−z_b)^2 over pairs),

where the outer color sum uses 1/k_a! times the sum over all ordered distinct colors at each group a. Every pairing joins two different groups. The right side is exactly the vacuum separated correlation of the zero-background-charge free-boson Miura current e_{k_a}(J_1,...,J_n) with normal ordering, where Σ_i J_i=0 and J_i(z)J_j(w) has singular coefficient P_ij/(z−w)^2. In particular T=−W_2 is the stress-tensor current at c=n−1, with two-point correlation (n−1)/(2(z−w)^4). No limit of nonlinear random distributions at coincident points is claimed.

The theorem also holds for an observable of the uncolored random multiweb m alone: take the conditional average of the entire joint product of the currents over all valid global edge-colorings of m. This conditional average has an explicit expression through derivatives of diagonal SL_n trace ratios, proved below. It cannot be replaced without argument by a product of separately averaged local observables.

## Explicit lattice construction and proof of convergence

Write C_δ applied to a function at ζ for the complex centered finite difference

    C_δ g(ζ) = i/√2 * [ (g(ζ+δ)−g(ζ−δ))/(2δ)
                     − i(g(ζ+iδ)−g(ζ−iδ))/(2δ) ].

It approximates i√2 ∂_ζ. For group a choose k_a distinct offsets ζ_{a,b}=z_a+ρ b, b=1,...,k_a. For positive ρ sufficiently small these are all distinct and in H; then δ sufficiently small makes all four endpoints used for every (a,b) distinct across all factors. This is essential: we only invoke the dimer height moment theorem at pairwise distinct points.

For a color i at slot (a,b) use the current factor A_{a,b,i}=C_δ ψ_i^ε(ζ_{a,b}). Let K_{a,b,i;a',b',j}^{ρ,δ} be the two-point covariance obtained by applying the same finite differences to P_ij G(z,w) at (ζ_{a,b},ζ_{a',b'}). We only use this covariance for distinct slots, so its definition involves no coincident evaluation. It is an explicit deterministic function independent of ε.

For one group a and an ordered distinct tuple i_1,...,i_{k_a}, write a point-split Wick product

    Q_a(i_1,...,i_k)= Σ_{R} (-1)^|R|
        (∏_{(b,c)∈R} K_{a,b,i_b;a,c,i_c}^{ρ,δ})
        (∏_{b unmatched by R} A_{a,b,i_b}).

The sum runs over all sets R of disjoint unordered pairs of slots within the group, including empty. Define

    W_{k_a,ρ,δ}^ε(z_a) = (1/k_a!) Σ_{i_1,...,i_k all distinct} Q_a(i_1,...,i_k).

This is symmetric under global color relabeling. The definition uses only finite height differences and explicitly computed constants at the prescribed mesoscopic separations.

For fixed ρ and δ satisfying the distinctness conditions, expand the product of Q_a and each linear difference. Every random term contains at most one height factor at each lattice point (for sufficiently small ε to preserve distinctness of approximations), so all its joint moments converge by the cited Kenyon proposition. Independence of original colors gives mixed moments by splitting factors by color; linear projection gives the stated matrix covariance P. The limit is precisely the finite Wick pairing expression with covariance K. In a product of Wick polynomials only pairings between distinct groups survive: for any full pairing having some within-group pairs, sum over each subset of those pairs chosen as subtractions in R, and the coefficient is (1−1)^l=0 for l>0. If no within-group pair then coefficient is 1. This is a finite algebraic identity, with no analytical interchange of infinite sums.

Next let δ→0 while ρ fixed. Covariance G is smooth off the diagonal. By differentiation,

    ∂_z∂_w G(z,w) = −1/[2(z−w)^2].

The image term log|z−bar(w)| vanishes under the indicated two holomorphic derivatives. Applying i√2 ∂ to both variables therefore gives

    lim_{δ→0} K_{a,b,i;a',b',j} = P_ij/(ζ_{a,b}−ζ_{a',b'})².

Only cross-group covariances remain, so all denominators remain nonzero when ρ→0. This proves the theorem by taking the final limit in the finite sum. The answer is independent of the choice of distinct offsets and of the precise finite differences converging to i√2∂. For a fixed finite collection of correlation tests one may also choose slowly vanishing scales δ(ρ), ε(δ,ρ) along a deterministic diagonal sequence, by the definition of the successive limits. No uniform microscopic rate or universal scale choice over arbitrary point configurations is asserted.

## Identification of current correlations

The rank-(n−1) centered Gaussian currents have contraction P/(z−w)^2, where P is the orthogonal projection onto the trace-zero color space. This identifies the Heisenberg system with n−1 free bosons. The standard quantum Miura transform of type A, expanded before setting the background-charge parameter to zero, has coefficients e_k of the n currents at zero charge, with normal ordering and conventional scalar signs; derivative terms in its coefficients have positive background-charge powers and disappear. Thus the right side above is the explicit separated vacuum correlation family of the zero-charge Miura currents, independent of any claim about a stochastic curve interpretation. At this special central charge we identify these particular free-field currents and their correlations, not invoke a generic-charge simplicity or strong-generation result without qualification.

For the spin-two consistency check, Σ_i J_i=0 implies e_2(J)=−(1/2)Σ_i:J_i²:. Therefore T=−e_2. Wick contraction gives

    E[T(z)T(w)] = (1/2) Σ_{i,j} P_ij² /(z−w)^4
                 = tr(P²)/(2(z−w)^4)
                 = (n−1)/(2(z−w)^4).

This confirms the central charge normalization. The higher spin two-point constants are explicit finite permanents of submatrices of P, summed over distinct color choices; the full theorem includes arbitrary mixed higher correlations. Under changing the half-plane chart by a real orientation-preserving Möbius map, 1/(z−w)^2 transforms by the two derivative factors and every slot pairs once, giving the expected weight k_a covariance of these chart-normal-ordered separated correlations. Stress anomalies under general coordinate maps outside these charts are not asserted away.

## Intrinsic uncolored trace realization

For each selected height location p in the domain, fix a discrete height path from the common boundary root to p. Domino height increments consist of deterministic terms ±1 and signed occupied-edge terms of magnitude 4 (equivalently the standard height difference formula in Kenyon's normalization). Thus h_i^ε(p)=d_p+Σ_e u_{p,e} I_i(e), with d_p deterministic, u_{p,e} signed path-crossing coefficient, and I_i(e) indicator that color matching i contains e. The same formula applies whether paths share segments or wind; height conventions fix the endpoint value.

For each p choose sources t_{p,i} with Σ_i t_{p,i}=0. Then the deterministic height offsets and the equal color expectations cancel in Σ_i t_{p,i} h_i(p), and relative projection likewise leaves it unchanged. Assign every black-to-white edge e diagonal transport

    Φ_e(t) = diag(exp(Σ_p t_{p,1} u_{p,e}),...,exp(Σ_p t_{p,n} u_{p,e})).

Its determinant is one by the per-point zero-sum source condition. DKS Prop 3.2 expands the multiweb trace into a sum over compatible colorings with the product of edge transports. Diagonality forces the colors at both ends of each edge to match. Prop 3.4 shows that in a planar web these coloring terms all have the same sign, which cancels in the ratio to the trivial-system trace. Conditional on the multiplicity vector m, all ordered colorings are equally likely, because the original independent dimer weights have product depending only on m. Therefore exactly,

    Tr_{Φ(t)}(m)/Tr_I(m)
       = E[exp(Σ_{p,i} t_{p,i} h_i^ε(p)) | m].

The denominator is nonzero for sampled webs. Rescale sources by π/(2√2) for normalized heights. Differentiation with respect to trace-zero sources in directions P e_i gives conditional mixed moments of ψ_i^ε at all locations. The finite difference operators are fixed linear combinations of these directions at the four selected points. Every Wick subtraction is deterministic and every term is a product of relative-height factors. Hence the conditional average of the whole product ∏_a W_{k_a,ρ,δ}^ε is explicitly a finite linear combination of such derivatives of the trace ratio at zero, entirely determined by the uncolored m and the marked-point paths. Taking expectation over m yields the identical joint correlation by the tower property. This is a gauge-trace interpretation, not an assumption about uniform local recoloring at different marked points.

The connection can be viewed as having diagonal sources along paths to marked punctures, but the algebraic calculation does not require flatness at those punctures. No additional claim regarding gauge fields in the continuum is needed.

## Limitations and priority

The proof is a synthesis of Kenyon's known height moment theorem, DKS's trace expansion and the known free-field Miura construction. The novel status of this particular lattice-observable synthesis has not been independently established. The explicit limit applies to every rank and all separated bulk current spin correlations within the stated Temperleyan discretization and successive scaling procedure. It is a rigorous restricted realization of the W-algebra aspect of the IPAM outlook, not convergence of branching web geometry, local uncolored random interfaces, or a generalized SLE law. K222 remains partial at the original broad scope. No end-to-end Lean proof is claimed.

## Exact higher-spin normalization

For equal spin k at two distinct points, the formula reduces to

    E[W_k(z)W_k(w)] = C(n,k)/(z−w)^(2k),
    C(n,k) = binom(n,k) Σ_{a=0}^k binom(k,a) binom(n−a,k−a) (k−a)! (−1/n)^(k−a).

Different spins have zero two-point function because pairings must match every slot in one group to a slot in the other. To derive the coefficient, sum per(P_{S,T}) over all k-element color subsets S,T. Expand P=I−(1/n)11^T in the permanent, choosing a positions where one uses identity entries; these correspond to an a-element subset of S∩T, with fixed matching of those positions. All remaining (k−a)! pairings use the constant entry −1/n. For fixed S there are binom(k,a) such identity-position choices and binom(n−a,k−a) choices of T containing them. Sum over S. This gives the displayed rational formula. It is strictly positive because it is the Gaussian Wick-chaos squared norm of the nonzero homogeneous polynomial e_k restricted to the sum-zero subspace with Euclidean metric; e_k does not vanish identically there, as witnessed by any k nonzero coordinates summing to zero and all others zero. For k=2 the coefficient simplifies to (n−1)/2 as above.

verify_W_current_constants.py independently computes the permanent sums in small ranks and compares the exact closed formula; it also checks the projection normalization and finite Wick inclusion-exclusion identity on toy group sizes. The finite arithmetic tests supplement the written proof and are not claimed as formalization of Kenyon's analytic theorem.

## Negative result: the naive Wick-mollified W-current random distributions do not converge

The separated CFT correlation limit established above should not be interpreted as convergence of the corresponding unrescaled smooth Wick currents to ordinary probability-valued generalized functions. In fact we can prove an exact obstruction for every spin k≥2 and every rank n≥k.

Work with the continuum trace-zero GFF ψ on H, covariance P_ij G. Let η be a real nonnegative smooth compactly supported mollifier on R² with integral 1, η_δ(x)=δ^−2η(x/δ), and smooth the currents J_i=i√2 ∂ψ_i by convolution with η_δ away from the boundary. Let J_{i,δ} denote these complex smooth Gaussian random fields. Define W_{k,δ}(z)=Σ_{S⊂[n],|S|=k} :∏_{i∈S} J_{i,δ}(z):, with actual Gaussian Wick ordering relative to the covariance of the smoothed fields. Let f be any nonzero real smooth compactly supported test function in H and X_δ=∫ f(z) W_{k,δ}(z) d²z.

**Theorem.** X_δ is not tight as δ→0, even though its separated holomorphic correlations have the stated finite CFT limits. More precisely,

    E|X_δ|² ~ C(n,k) π^k δ^(−2(k−1))
              · (∫_{R²} (η*tildeη)(u)^k d²u)
              · (∫_H f(z)^2 d²z),

where tildeη(u)=η(−u) and C(n,k)>0 is the exact rational coefficient above. There exist constants c,c'>0 independent of δ sufficiently small such that P(|X_δ|≥c δ^(−(k−1)))≥c'. In particular these fields cannot converge in law as random distributions on H with no additional renormalization or reinterpretation.

To prove it, use the **conjugate** current covariance, which differs drastically from the holomorphic covariance used in separated CFT correlations:

    E[J_i(z) overline{J_j(w)}]
      = 2P_ij ∂_z ∂_{bar w} G(z,w)
      = P_ij [π δ_Dirac(z−w) + (z−bar w)^−2].

Here the first term follows from Δ log|z|=2π δ_Dirac with 4∂∂bar=Δ; the image term is a smooth function on compact subsets of H×H. These are distributional identities before mollification. Accordingly the mollified scalar covariance is

    C_δ(z,w) = π δ^−2 K((z−w)/δ) + R_δ(z,w),
    K=η*tildeη,

with R_δ uniformly bounded for z,w in a fixed compact set containing supp f, and K smooth nonnegative compactly supported. The full covariance matrix is P_ij C_δ.

By Wick's theorem, only cross-contractions contribute between W_{k,δ}(z) and its conjugate at w. Summing over color subsets gives exactly

    E[W_{k,δ}(z) overline{W_{k,δ}(w)}] = C(n,k) C_δ(z,w)^k.

Indeed this is the same permanent sum as in the holomorphic two-point calculation, with scalar covariance replaced by C_δ. Therefore the second moment after smearing is the integral of this kernel against f(z)f(w). Expand the kth power. The leading delta-like term integrates to

    π^k δ^(−2k+2) ∫ d²z ∫ d²u f(z) f(z−δu) K(u)^k,

which has the asserted leading constant by dominated convergence. Every term with j powers of the delta-like term, 1≤j≤k−1, has absolute integral O(δ^(−2j+2)) because K is compactly supported, while the j=0 smooth term has bounded integral. Thus the leading term dominates, including for k=2; its coefficient is positive.

Finally X_δ lies in the kth homogeneous real-Gaussian Wiener chaos after allowing complex coefficients: it is an integral of a Wick polynomial of fixed degree k in linear Gaussian variables. By the standard Gaussian chaos hypercontractive inequality, its real and imaginary parts satisfy ||Re X_δ||_4≤3^(k/2)||Re X_δ||_2 and likewise for Im X_δ. Hence E|X_δ|^4 ≤ 2·3^(2k)(E|X_δ|²)^2. This bound can also follow directly from the fixed-chaos Wick pairing formula and Cauchy–Schwarz on its kernels. Apply Paley–Zygmund to the nonnegative variable |X_δ|²: its probability of exceeding half its mean is at least 1/(8·3^(2k)). The mean diverges like the displayed positive constant times δ^−2(k−1). The resulting uniform positive tail probability establishes non-tightness.

The obstruction is specific to this ordinary random distribution and this natural unscaled Wick-mollification procedure. It neither contradicts vertex-operator algebra/CFT correlation functions, nor excludes alternative generalized frameworks, rescalings, nonlocal observables, or branching interfaces. It explains mathematically why a separated correlation scaling theorem is a meaningful but distinct target from a probabilistic W-current field convergence assertion.

## Full renormalized random-distribution limit: independent complex white noises

The preceding non-tightness theorem has a complementary probabilistic limit. For a **radial** real nonnegative smooth compactly supported mollifier η of integral one, set

    Y_{k,δ}(f) = δ^(k−1) ∫_H f(z) W_{k,δ}(z)d²z,
    σ_{n,k}² = C(n,k) π^k ∫_{R²} K(u)^k d²u,   K=η*tildeη.

Then for fixed rank n all spins k=2,...,n converge jointly to independent circular complex Gaussian white noises with intensity σ_{n,k}². Precisely, for all finite lists of smooth compactly supported real tests, their joint complex law converges to that of centered complex Gaussians Z_k(f) having

    E[Z_k(f) overline{Z_l(g)}] = 1_{k=l} σ_{n,k}² ∫ f(z)g(z)d²z,
    E[Z_k(f) Z_l(g)] = 0.

Furthermore the family is tight as random distributions after every compact cutoff in any local negative Sobolev topology H^−s with s>1. Together with finite-test convergence this identifies the local distribution-valued limit. This is the ordinary probabilistic limit of these rescaled continuum observables; it is Gaussian and white, rather than the nontrivial separated W-current correlations of the unrescaled fields. The mollifier-dependent intensities are exact.

### Covariances and pseudocovariances

The conjugate covariance of equal spins converges to the asserted white-noise intensity by exactly the variance calculation above, now inserting f(z)g(w). Different spins have no full cross-pairing, so they give zero.

The nonconjugate current covariance, as a distribution, has the scalar form H(z−w)=pv(1/(z−w)^2); this follows by applying i√2∂ in both variables to G, with the image term vanishing. Here pv is the canonical distributional derivative of 1/z, so has scaling degree two and angular spin −2. Let B=K*H. It is smooth, bounded, has |B(u)|≤C(1+|u|)^−2, and satisfies B(e^{iθ}u)=e^(−2iθ) B(u) because K is radial. The mollified scalar covariance is exactly δ^−2 B((z−w)/δ), for z,w away from the boundary by the support size of the mollifier. The decay follows directly by convolution outside twice the compact support of K and smoothness on its interior.

Consequently the nonconjugate covariance of equal spins equals

    C(n,k) ∫ d²z ∫ d²u f(z)g(z−δu) B(u)^k.

Since k≥2, |B|^k is integrable in two dimensions. Dominated convergence yields C(n,k)∫fg · ∫B^k. The latter integral is zero: rotation multiplies the integral by e^(−2kiθ), and a rotation with this phase unequal to one forces zero. This proves the circularity, including joint pseudo covariance zero between different spins.

### All connected cumulants vanish

At any fixed compact set containing the supports of the tests, every mollified current covariance (conjugate, nonconjugate, or their conjugates) has magnitude bounded by

    C δ^−2 (1+|z−w|/δ)^−2.

For the nonconjugate kernel this is the decay of B; for the conjugate kernel it follows from the compact support of K and the uniform bound on the smooth image remainder (on a fixed compact set the displayed bound is bounded below by a positive constant, up to the prefactor C). The color projection entries are bounded, so the same estimate holds for each matrix element.

Take any mixed cumulant of r≥3 normalized variables Y_{k_a,δ}(f_a) or their conjugates; write d=Σ_a k_a/2, the number of edges in a full Wick pairing, if integral. By Wick ordering there are no within-group pairs. The moment-cumulant identity leaves only pairings whose graph on the r groups is connected: a pairing whose graph has more than one connected component cancels in the partition Möbius inversion, while a connected pairing contributes once. If total degree is odd there are no pairings and the cumulant vanishes identically.

For each connected graph with d edges choose a spanning tree (r−1 edges). Bound the scalar part of every edge by Cδ^−2 times q((z−w)/δ), where q(u)=(1+|u|)^−2. Drop q factors for all non-tree edges using q≤1. The normalization from the variables is δ^(Σ_a(k_a−1))=δ^(2d−r), so after extracting δ^−2d the prefactor is δ^−r. Integrate the remaining r−1 tree factors over the test supports, with bounded test functions. Repeatedly remove a leaf of the spanning tree; at each stage,

    sup_{z in compact} ∫_{w in compact} q((z−w)/δ)d²w
          = O(δ² log(1/δ)).

The final root integral is bounded by the compact area. The magnitude of the connected contribution is therefore

    O(δ^(r−2) (log(1/δ))^(r−1)) → 0.

There are finitely many diagrams and color choices for these fixed spins and r, so the same bound applies to the entire cumulant. First cumulants vanish by Wick ordering; second cumulants converge as above. By the finite moment-cumulant expansion, all joint real and imaginary moments converge to the stated centered complex Gaussian moments. Gaussian laws are moment determinate; bounded even moments yield tightness and uniform integrability in each finite-dimensional list, so the moment method proves convergence in law.

### Local distribution tightness

For a compact set A inside H, the same covariance calculation gives, uniformly for real or complex f supported in A,

    E|Y_{k,δ}(f)|² ≤ C_A ||f||_{L²}².

Indeed the normalized absolute conjugate covariance kernel is bounded by Cδ^(2k−2) δ^−2k q((z−w)/δ)^k = Cδ^−2 q((z−w)/δ)^k whose L¹ norm is bounded since k≥2. Young's convolution inequality proves the claim, extending a test by zero outside A. The bound also holds for each spin separately and therefore for their finite product family.

Take a rectangle D with closure in H and a smooth compact cutoff χ supported in D. In the Dirichlet sine-eigenbasis e_j of L²(D), the variance bound gives E|Y_{k,δ}(χ e_j)|²≤C||χ||_∞² uniformly. Define the negative Sobolev norm using eigenvalues λ_j of the rectangle's Laplacian. For each s0>1, Σ_j(1+λ_j)^−s0<∞ by the explicit two-dimensional sine spectrum. Therefore the expected squared H^−s0 norm of χY_{k,δ} is uniformly bounded. For any s>s0 this gives tightness in H^−s because the H^−s0 balls are relatively compact in H^−s (truncate the spectral expansion, whose tail operator norm tends to zero). The joint finite-eigenfunction laws converge to those of the cutoff complex white noise by the finite-test result. Tightness and uniqueness of the law determined by these coefficients imply convergence in H^−s for the cutoff. Choosing s0∈(1,s) proves the stated range. An exhaustion by compact cutoffs gives the consistent local random-distribution limits.

This derivation uses no unproven assumption about CFT or interface convergence. It concerns the ordinary continuum probability model of the centered multi-dimer GFF limit. One can approximate its smoothed, smeared Wick observables at each fixed δ by finite sums of smooth height test integrals and then choose a slowly vanishing lattice/approximation/δ diagonal for any fixed finite collection of test laws, using Kenyon's GFF theorem and finite polynomial operations. It is NOT a uniform claim about taking δ comparable to the lattice spacing or a proof of web geometry convergence. The continuum white-noise limit and the unscaled non-tightness theorem are distinct exact mathematical statements.
