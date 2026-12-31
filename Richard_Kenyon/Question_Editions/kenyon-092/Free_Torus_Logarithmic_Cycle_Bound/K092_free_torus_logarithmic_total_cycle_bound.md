# K092 — new logarithmic bound on total free 3D magnetic cycle count

**Written scope.** On the free nearest-neighbor cubic unit torus with mesh h=1/n and a fixed smooth periodic nontrivial U(1) connection A (no nonzero global parallel section), the expected number of component cycles satisfies E K_n = O_A(log(2n)). A fixed macroscopic cutoff r>0 has E K_n(diam≥r) ≤ C_A r^{-1} log(2n), for 0<r≤r_0. This is a new global count control beyond the prior free 3D no-small-cycle theorem; does not establish tight finite count or uniqueness. The remaining logarithm is associated with worst-case capacity of connected macroscopic vertex sets. Source Kassel–Kenyon, https://arxiv.org/pdf/1211.6974v2, §6 item 7 is still broader and unresolved.

## 1. Determinant comparison avoiding scalar free zero-mode singularity

Let L_A=6I−Adj_A and L_0 the scalar analogue. Write P_A=I−L_A/12 and P_0=I−L_0/12, positive semidefinite lazy transition operators. By the prior magnetic spectral-gap proof, L_A≥c_A n^-2 I. The scalar constant mode of P_0 has eigenvalue 1; replace it by q=1−n^-2, leaving all other modes untouched, to obtain P_reg. Put L_reg=12(I−P_reg), so det L_reg=12 n^-2 det' L_0.

For any nonempty vertex set T, let D=V\\T, with P_{A,D},P_{0,D} the principal submatrices, and let r_D be the largest eigenvalue of P_{0,D} (use r_D=0 if D empty). Define

R(T) = [det L_{A,D}/det L_A] / [det L_{0,D}/det L_reg].

All denominators positive, with the empty determinant equal to one. Expand each determinant via trace logarithm of the lazy operator. Exactly

log R(T)=Σ_{t≥1} [tr P_A^t−tr P_{A,D}^t−tr P_0^t+tr P_{0,D}^t+1−q^t]/t.

For 1≤t≤n² the difference of magnetic full and principal traces is the signed real closed-path mass of lazy loops hitting T, dominated term by term by the corresponding scalar mass (holding steps included). Thus each bracket is ≤1−q^t, and the sum in this range is bounded by Σ n^-2 ≤1.

For t>n² abandon the nonpositive term −tr P_{A,D}^t; it is nonpositive because P_{A,D} is positive semidefinite. By interlacing, the eigenvalues of P_{0,D} apart from its largest are bounded termwise by the nonconstant eigenvalues of P_0 (arrange in decreasing order; if D empty use the upper bound 0). Consequently the bracket is ≤tr P_A^t+r_D^t−q^t. The global magnetic heat trace has bound C_A exp(−c_A t/n²) in this range: use magnetic gap on the extra time after floor(n²/2), and dominate the trace at floor(n²/2) by the scalar lazy torus trace O(1), via closed-path domination and standard heat kernel. Thus its sum after division by t is uniformly bounded. If r_D≤q the remaining terms are nonpositive. If r_D>q, all are nonnegative and their sum is bounded by the full t-series log((1−q)/(1−r_D)). We get

 R(T) ≤ C_A max(1, n^-2/(1−r_D)).                              (1)

For nonempty D, 1−r_D=λ_min(L_{0,D})/12. This comparison does not assume a scalar inverse on the free torus or a scalar global mass on every vertex.

## 2. Connected set diameter and scalar killed gap

For fixed r∈(0,r_0], r_0 sufficiently small, any connected cycle vertex set T of physical diameter≥r contains m≥c rn sites x_1,...,x_m separated in some cyclic lattice coordinate by exactly their distinct coordinate levels over an arc of length m−1≤n/4. Indeed take two vertices at physical distance ≥r (up to O(h) interpolation error; for n≥C/r); at least one coordinate has circular separation ≥rn/√3. Follow a path inside T between them. The coordinate path visits every successive level along at least one coordinate arc of length c rn, before exiting the arc. Choose the first vertex at each such level. Distances are bounded below by |i−j| (in lattice units), because m−1≤n/4.

Let μ be the uniform probability measure on these m sites, and let G_0^+ be the mean-zero pseudoinverse on the discrete torus. Standard lazy heat kernel estimates give

 |G_0^+(x,y)| ≤ C[(1+dist_torus(x,y))^-1 + n^-1].

For clarity, sum (P_0^t(x,y)−n^-3)/12 over t≥0. Up to n² use the periodized infinite-lattice Gaussian bound and add n^-3, giving C/(1+dist)+C/n by integral comparison. Beyond n² the spectral gap and the time-n² heat kernel, via Cauchy–Schwarz on two endpoint rows and the middle mean-zero spectral contraction, bound the absolute residual by C n^-3 exp(−c t/n²), whose sum is O(1/n).

Therefore μ^T G_0^+ μ ≤ C [log(2m)/m + n^-1], summing (1+|i−j|)^-1 over the pair indices. For any f vanishing on T, let mean f = n^-3 Σ_x f(x). Since μ f=0, dual Cauchy–Schwarz in spectral decomposition of L_0 gives

 |mean f|² ≤ (f^*L_0 f) μ^T G_0^+ μ.

The scalar torus Poincaré inequality gives Σ |f−mean f|² ≤ Cn² f^*L_0 f. Consequently

 Σ|f|² ≤ C[n²+n³ log(2m)/m] f^*L_0 f
        ≤ C_r n² log(2n) f^*L_0 f,

with C_r≤C/r. Hence 1−r_D≥c r/[n² log(2n)]. The case D empty was already covered in (1). Combining,

 R(T) ≤ C_A r^-1 log(2n)                                     (2)

for any macro cycle T.

## 3. Exact unicycle quadratic normalization

For free scalar graph L_0 the determinant vanishes, but det' L_0>0. The bundle matrix-tree theorem from Kassel–Kenyon gives, expanding at s=0,

 det L_{sA} = s² Σ_γ (∮γ A)² det L_{0,V\\Vγ} + O_n(s⁴).

Only one-component-cycle configurations contribute to order s²: their cycle factor 2−2cos(sθ)=s²θ²+O(s⁴), while each complement is a scalar rooted forest. This coefficient identity is exact at any fixed n.

The smallest eigenvalue of L_{sA} is at most the Rayleigh quotient on the normalized constant vector. On unit-conductance nearest-neighbor edges, |1−exp(i s∫_eA)|≤|s|C_A h, so this quotient ≤C_A s² h². All the other eigenvalues converge as s→0 to those of L_0 by finite matrix continuity. Therefore

 Σ_γ θ_γ² det L_{0,V\\Vγ} ≤ C_A n^-2 det' L_0.                (3)

No uniform O_n(s⁴) estimate is needed because the coefficient is taken first at fixed n.

## 4. Summing the actual probabilities

Exact bundle CRSF inclusion gives

 P(γ)=(2−2cos θ_γ) det L_{A,V\\Vγ}/det L_A.

Since 2−2cos θ≤θ², equations (2)–(3) imply, using det L_reg=12 n^-2 det' L_0,

 E K_n(diam≥r)
 ≤ [C_A r^-1 log(2n)/(12 n^-2 det' L_0)] Σ_γ θ_γ² det L_{0,V\\Vγ}
 ≤ C_A r^-1 log(2n).

The prior free-torus K092 microscopic estimate gives E K_n(diam≤r)≤C_A r for any fixed small r with h≤r, under exactly the same smooth nontrivial connection hypothesis. Choose fixed r=r_0/2 to get E K_n=O_A(log(2n)). Pairwise cycle indicators are nonpositively correlated by the previously reviewed determinant formula; Var K_n≤E K_n. These facts do not remove the logarithm, prove an O(1) expectation, or show tightness of the unscaled count.

The principal obstruction in this approach is controlling the inverse scalar killed eigenvalue in (1) under the normalized quadratic unicycle measure in (3). Worst-case connected sets of macroscopic diameter can have capacity of order n/log n; deterministic connectedness alone cannot establish a uniformly macroscopic capacity. Recent primary LERW capacity results (https://arxiv.org/abs/2411.13505) concern ordinary LERW, not this curvature-weighted free-torus unicycle measure. Nor does recent 3D LERW/loop-catcher weak convergence (https://arxiv.org/abs/2610.12047) itself establish this inverse-capacity bound, cycle law, or joint magnetic holonomy limit. I do not claim a full K092 resolution or end-to-end Lean verification.

## 5. Additional independent attack on the missing inverse-capacity estimate

Let N=n³, `tau_n=det' L_0/N` be the ordinary spanning-tree count, and define the finite subprobability-up-to-constant curvature-weighted unicycle measure

    M_n(γ)= n² θ_γ² det L_{0,V\\Vγ}/det' L_0.

Equation (3) gives M_n(total)≤C_A. The exact remaining sufficient estimate for free count tightness, at fixed r>0, is

    ∑_{diam γ≥r} M_n(γ) max(1, [n² λ_min(L_{0,V\\Vγ})]^{-1}) ≤ C_{A,r}.      (*)

For the empty complementary domain use the inverse equal to zero. In particular a uniform small-gap estimate
M_n{diam≥r, n² λ_min≤s}≤C_r s^{1+ε} for some ε>0 would suffice; by the layer-cake representation it can also be weakened to uniform summability of 2^j M_n{diam≥r,n² λ_min≤2^{-j}}. The deterministic connected-set argument only excludes gaps below c r/log n, not enough for (*).

There is a precise ordinary-UST representation of this measure, so the measure-identification gap can be stated explicitly. Sample a uniform spanning tree S of the free torus and an independent uniform unoriented lattice edge e among 3N possibilities. If e∉S, write γ(S,e) for the fundamental cycle; otherwise take no cycle. Deleting any one of the |γ| cycle edges from a spanning unicycle produces a unique pair (S,e). Conversely every such pair comes from a spanning unicycle. The complement forest count for specified γ is exactly det L_{0,V\\Vγ}. Therefore for every nonnegative test F on cycles,

    ∑γ M_n(γ) F(γ)
      = 3n² E_{S,e}[ (θ_{γ(S,e)}²/|γ(S,e)|) F(γ(S,e)); e∉S ].            (**)

The path of S between the adjacent ends of e has the LERW law on the finite **free** torus stopped at the other end. Thus (**) is not the same measure as an ordinary infinite LERW segment of deterministic length, a radial LERW to an outer boundary, or a normalized killed bridge with distinct continuum endpoints. The two endpoints of the erased path merge in the continuum, and the macroscopic-cycle event is a rare detour. Moreover the tilt θ²/|γ| is global and unbounded relative to the unconditioned law on the relevant scaling. A crude deterministic bound |θ|≤C h |γ| yields n² θ²/|γ|≤C |γ|≤Cn³, insufficient to transfer ordinary probability estimates without a genuinely quantitative weighted tail.

I directly checked primary sources:
- https://arxiv.org/pdf/2411.13505, §4 Lemma 4.1/Proposition 4.2, shows a hitting estimate and scaling of capacity of the initial segment of the ordinary infinite LERW in Z³. Its upper-probability estimate uses δ≤δ₀(ε) with no uniform rate asserted in the theorem. It does not yield an inverse moment in the adjacent-endpoint rare-detour and curvature-tilted law (**).
- https://arxiv.org/pdf/2610.12047, Theorems 1.1–1.2, Remark 1.7, and §2.10, identifies Hausdorff limits through the Brownian recovery property and adapts to normalized killed bridges between **distinct macroscopic** interior points. It explicitly does not supply the relevant quantitative convergence rate; the bridge theorem is not stated for adjacent endpoints merging in a free periodic torus. Its multipath construction is entangled ranges of independently sampled normalized bridges, rather than the disjoint-cycle conditioning and tilt in (**). A limit of ordinary compact ranges also does not alone identify the line integral θ in (**).
- The 3D one-/two-point LERW and Minkowski-content results at https://arxiv.org/abs/2403.07256 and Hölder result https://arxiv.org/abs/2111.04977 are useful ingredients, but I found no theorem giving the joint rare-detour normalization, inverse-capacity tail, and uniform integrability under the actual global curvature tilt.

I also considered comparison by splitting the fundamental cycle at two macroscopically separated marks to apply the normalized-bridge result, but the two erased arcs must avoid each other, their endpoint weights and the extra factor 1/|γ| in (**) matter, and the holonomy spans both arcs. No uniform quantitative disintegration avoiding the rare-return normalization was established. I cannot validly use these literature results as an unconditional proof of (*). Retain the logarithmic bound only; free count tightness, curve-level convergence, and global higher-dimensional classification remain unresolved.
