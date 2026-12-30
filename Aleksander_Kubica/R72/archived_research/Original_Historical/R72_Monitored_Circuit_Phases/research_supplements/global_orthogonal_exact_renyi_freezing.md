# Exact Born-averaged Rényi temporal root spectrum for globally Haar-orthogonal efficient instruments; freezing at order 3/4

Written proof December 24, 2026. This is a finite-dimensional GLOBAL real-orthogonal dynamics theorem, distinct from the previously audited complex Haar theorem and native spatial results. No Lean formalization or external priority assurance.

## 1. Statement

Fix finite D≥2. Work on a complex quantum Hilbert space C^D but restrict initial density ρ_0 to real symmetric PSD in the chosen computational basis, and the efficient instrument to real Kraus matrices K_y with one matrix per retained outcome, Σ_y K_y^T K_y=I. The initial mixed state has rank≥2. Independently at each step, draw Haar O(D) and apply that real unitary, then the fixed instrument with actual Born outcome probabilities. Retain gate and outcome records. An iid classically randomized finite instrument independent of current orthogonal and prior history, with its identity recorded, is allowed by averaging its coefficients. No claim for complex initial matrices or complex Kraus with only real Haar randomization; their Schmidt support need not be a real subspace. This same-dimension repeated theorem is stated for K_y:D→D; the one-step rectangular lemma permits other finite output dimensions.

Use S_a the usual Rényi entropy on normalized conditional ρ_t, including Hartley S_0=ln rank, von Neumann S_1, min entropy S_∞=−ln λ_max. Natural logs. Let E_y=K_y^T K_y. Draw an orthonormal pair (u,w) of real Haar columns in R^D. For E≠0 define
X_E=u^T E u,
W_E=w^T E w−(u^T E w)^2/(u^T E u).
The denominator is positive a.s.; W≥0, and W=0 for rank-one E. For 0<b≤3/4 define
Γ_b = Σ_{y:E_y≠0} E_{u,w} X_E^(1−b) W_E^b.
In iid randomized case average this over the instrument. Then for every a∈[0,∞],

lim_(t→∞) (E_actual S_a(ρ_t))^(1/t)
= Γ_(min(a,3/4))          if a>0,
= Γ_0:=Σ_(rank E_y≥2) Tr E_y / D     if a=0.

For a pure initial state all conditional states remain pure and the root is zero regardless of Γ. For 0<a<3/4 there are two-sided positive constant-factor mean entropy bounds in time (constants depend on D,a and fixed initial state). At and above order3/4 the root equality holds, not necessarily constant-factor mean entropy comparison. All statements concern fixed D before t→∞, with no simultaneous large-D assertion.

Moreover the root function is continuous on a∈[0,∞], analytic on a∈(0,3/4) and exactly constant on [3/4,∞]. If the instrument contains at least one nonscalar effect of rank≥2 (with positive probability for randomized instruments), the root strictly decreases on [0,3/4], has first derivative zero at a=3/4, and has a strictly positive left second derivative versus right second derivative zero. If all effects are scalar multiples of identity or rank-one, the root function is flat (no strict freezing kink); if all effects rank1 it is identically zero, if all effects scalar it is identically one for mixed initial. This is the real symmetry-class counterpart of the complex global Haar exact root freezing at order1. It is NOT an assertion about typical Lyapunov exponents or entropies after taking a large-system scaling limit, nor any local circuit memory lifetime.

For a projective measurement with nonzero orthogonal effects of ranks r_y, r≥2 effect coefficient at 0<b≤3/4 is explicitly
c_b(r,D)=[Γ(r/2+1−b)Γ(D/2)/(Γ(r/2)Γ(D/2+1−b))]
          [Γ((r−1)/2+b)Γ((D−1)/2)/(Γ((r−1)/2)Γ((D−1)/2+b))].
Rank-one effects contribute zero; rank-D projection contributes one. The temporal root for positive entropy order a is the sum of c_(min(a,3/4)) over projectors, including unequal ranks.

## 2. Real rank-two homogeneous spherical potential

Let z be a real parameter in (-1,1), and put b=(1+z)/2∈(0,1). For positive two eigenvalues a_1,a_2 define

g_z(A)=(a_1 a_2)^((1+z)/2) E_{θ} (a_1 cos²θ+a_2 sin²θ)^(-z),

where θ uniform on [0,2π). This is symmetric, homogeneous of degree one, positive on rank2, and equals u for A=uI₂. For the z range above it extends continuously to zero at rank≤1: proof by asymptotics below for z≤1/2 and by symmetry for the remaining interval. In the rest of this proof the relevant strip is -1<Re z<1, with complex analyticity used near z=1/2.

Concavity and coordinate monotonicity on 2×2 PSD: if -1<z≤0, each integrand is the weighted geometric mean of three positive linear functions a_1,a_2,L_θ=a_1 cos²θ+a_2 sin²θ with nonnegative exponents (1+z)/2,(1+z)/2,−z summing to1. Weighted geometric mean is concave and coordinatewise increasing. If 0≤z<1, the integrand instead equals (√(a_1 a_2))^(1−z) (a_1 a_2/L_θ)^z, a weighted geometric mean of concave increasing geometric and weighted harmonic means. The latter concavity follows by elementary Hessian; hence the entire integrand is concave and increasing. Average θ and use continuity at boundaries. Symmetric concave spectral lift yields concavity on real symmetric PSD 2×2 matrices. In particular g_z(A)≤Tr A/2 by concavity/symmetry. We do not assert this g_z is an entropy itself or operator-monotone in arbitrary matrix variables.

For invertible real S of size2 with |det S|=1 define
φ_z(S)=E_{v uniform S¹} ||S v||^(-2z).
It depends only on singular values and is invariant under left/right O(2). Writing x=.5 ln(a_1/a_2)≥0 for a_1≥a_2>0, g_z(A)=sqrt(det A) φ_z(A^(1/2)/(det A)^(1/4)), and φ_z in this radial coordinate is E (cosh x+sinh x cos2θ)^(-z). The following elementary multiplication identity holds for any determinant-magnitude-one S,T and independent Haar R∈O(2):
E_R φ_z(S R T)=φ_z(S) φ_z(T).
Proof: integrate first over v; write Tv=||Tv|| v' with unit v'; R v' is uniform sphere and independent in law of v, so ||S R T v||^(-2z)=||Tv||^(-2z)||S R v'||^(-2z). Integrating over R then v gives the product. This is a standard spherical-function identity, included for completeness.

Symmetry φ_z(S)=φ_(1−z)(S): transform the unit-circle integration variable by v→w=S v/||Sv||. Its angle Jacobian magnitude |det S|/||Sv||²=||Sv||^−2 follows by differentiating the normalized map, or from the determinant of two adjacent tangent vectors. Also ||Sv||=1/||S^−1 w|| and dθ_v=||S^−1 w||^−2 dθ_w. Thus the transformed integrand is ||S^−1 w||^(−2(1−z)), and φ_(1−z)(S^−1)=φ_(1−z)(S) because the inverse exchanges the two determinant-one singular values. The identity holds for all real z and positive definite S; it also holds for complex z by the same change of variables. In particular g_z=g_(1−z) for interior parameters where both defined, with symmetry through z=1/2.

## 3. Small eigenvalue asymptotics; critical logarithmic correction

Set a_1≥a_2>0, r=a_2/a_1, b=(1+z)/2. Then
g_z(A)=a_1^(1−b) a_2^b I_z(r),
I_z(r)=E_θ (cos²θ+r sin²θ)^(-z).
For −1<z<1/2, I_z(r) converges to the finite positive I_z(0)=E |cosθ|^(−2z). When z≥0, dominated by |cosθ|^(-2z), integrable because 2z<1; when z<0 integrand bounded by1 and limit positive. Uniform positive lower and finite upper for r∈[0,1] follow by continuity and positivity. Therefore g_z is comparable to a_1^(1−b)a_2^b. For normalized rank2, this is comparable to S_b for b∈(0,3/4): S_b((1−ε,ε))/ε^b→1/(1−b) and positivity on compact away from zero.

At z=1/2, b=3/4, I has a logarithm. By quadrant symmetry and y=cosθ,
I_(1/2)(r)=(2/π)∫_0^1 dy / [sqrt(y²+r(1−y²)) sqrt(1−y²)].
For y≤1/2 this integrand differs from 1/sqrt(y²+r) by at most C y²/sqrt(y²+r)≤C y: use y²+r(1−y²)=(y²+r)(1−r y²/(y²+r)) and r y²/(y²+r)≤y². On y≥1/2 the integral is bounded uniformly. Thus
I_(1/2)(r)=(2/π) asinh(1/(2√r))+O(1)=(1/π)ln(1/r)+O(1)
as r↓0. In particular I_(1/2)(r) is comparable to 1+ln(1/r) uniformly r∈(0,1]. The critical g_(1/2) is comparable to a_1^(1/4)a_2^(3/4)(1+ln(a_1/a_2)). The additional logarithm is real and must not be replaced by a constant near purity. These estimates justify continuous zero extension at rank≤1 (including symmetry z>1/2).

For the comparison needed later, if 0<δ<1/2 and x=.5 ln(a_1/a_2), then
g_(1/2−δ)(A)/g_(1/2)(A) ≥c_δ exp(δ x)/(1+x),
a_2/g_(1/2)(A) ≥c exp(−x/2)/(1+x).
Indeed b for 1/2−δ is 3/4−δ/2, so ratios follow by the displayed powers and logarithm. Both estimates are homogeneous and uniform over positive rank2 matrices, independent of their total trace.

## 4. Exact rank-two effect multiplier and critical analyticity

For any fixed real orthonormal 2-column input V and a fresh Haar O(D), let F=K O V, B=F^T F=V^T O^T E O V, E=K^T K. B is conjugation invariant under O(2) and a contraction. If rank E≥2 it is positive definite almost surely: a random orthogonal 2-frame projected to a fixed subspace of dimension≥2 has full rank generically, e.g. Gaussian orthonormalization and nonzero minors. If rank E≤1 the output is rank≤1 and g_z vanishes. The normalized determinant-one matrix product for F A F^T reduces to B^(1/2)A^(1/2) on the two nonzero eigenvalues; relative orthogonal eigenorientation is uniform by right invariance. The spherical product identity of Section2 and homogeneity therefore give
E_O g_z(F A F^T)=c_z(E) g_z(A), c_z(E)=E_O g_z(B).
Here g_z on larger rank≤2 outputs uses the two nonzero eigenvalues, with a zero if rank1; zero A yields zero. Singular A and rank-deficient B covered by continuity. This is valid for all real z∈(-1,1) and any finite output dimension of K.

For −1<z≤1/2, b=(1+z)/2, determine c_z by A_ε=diag(1,ε), ε↓0. Eigenvalue comparison A_ε^(1/2) B A_ε^(1/2)≤A_ε and coordinate monotonicity give 0≤g_z(F A_ε F^T)/g_z(A_ε)≤1. For rank≥2 effect, larger output eigenvalue tends to B_11=X_E>0, smaller is ε detB divided by the larger, hence asymptotic ε W_E, W_E=detB/B_11>0. When z<1/2 the I_z factor ratio tends to1 by finite positive limit; for z=1/2 also tends to1 by the exact logarithmic asymptotic in Section3, since the new ratio r' is a positive constant times ε(1+o(1)). Dominated convergence yields
c_z(E)=E X_E^(1−b) W_E^b.
Rank-one effects contribute zero; thus summing instrument outcomes gives total Γ_b exactly for b∈(0,3/4], and Γ(z):=Σ_y c_z(E_y) is the coefficient in spherical parameter even above z=1/2 (where actual entropy root will freeze rather than follow the analytic continuation). This is an efficient instrument coefficient: for full unnormalized branch A_y with p_y=Tr A_y, and any projected reference pair P, p_y g_z(P A_y P/p_y)=g_z(P A_y P). Summing actual Born probabilities uses the above exact homogeneous integral, not forced or uniformly chosen outcomes.

For analytic control, define g_z for complex z with −1<Re z<1 by the same integral for positive eigenvalues, and zero for fixed singular matrices. Pointwise entire in z for fixed rank2 matrix. Taking absolute value yields |g_z(B)|≤g_(Re z)(B)≤Tr B/2. Each nonzero effect's Haar integral finite, and summing complete effects gives Σ E Tr B=2. Thus Γ(z) is holomorphic on this strip by dominated Cauchy/Morera, bounded in absolute value by1. This extends to iid randomized instruments since completeness gives the same uniform integral bound. Symmetry near z=1/2 follows from the circle change of variables; consequently Γ'(1/2)=0. If Γ_c:=Γ(1/2)>0, then
ln(Γ(1/2−δ)/Γ_c)=O(δ²)
for small real δ, by analytic evenness.

For positivity endpoints: Γ_c=0 exactly if all nonzero effects are rank1 (or almost surely under external randomized instrument), since for rank≥2 effect g_(1/2)(B)>0 a.s. If every effect scalar then conditional nonzero Kraus operations are scalar times orthogonal matrices on fixed D-dimensional space, and state spectra never change. Conversely Γ_c=1 forces scalar effects. To see this, for general real effects the conditional second-column identity gives Σ E W_E = [D−Σ E_u(u^T E²u)/(u^T E u)]/(D−1)≤1, with equality iff all effects scalar by the same Cauchy-Schwarz equality argument as complex case. Hölder over outcomes and Haar frames gives Γ_c≤(Σ E X_E)^(1/4)(Σ E W_E)^(3/4)=(Σ E W_E)^(3/4). Hence Γ_c=1 implies scalar effects. We treat Γ_c=0 and1 directly; the main tilt handles all 0<Γ_c<1.

## 5. Higher-rank fixed-basis comparisons and exact low-order root

Since all dynamics are real, choose a real purification of initial ρ_0 with a real reference eigenbasis, padding its rank≤D if necessary. All conditional branch vectors and their projected reference pairs remain real, and every Schmidt subspace has a real orthonormal basis. Fix these reference coordinate pair projections P_ij for all times. Let F_z(A)=Σ_{i<j} g_z(P_ij A P_ij), with trace-one full reference A. For −1<z<1/2, b=(1+z)/2∈(0,3/4), there are constants K_1,K_2>0 depending only on D,b such that
K_1 F_z(A)≤S_b(A)≤K_2 F_z(A)
for every normalized reference matrix in any fixed real orthonormal basis. The proof mirrors the complex fixed-basis comparison and is provided here to avoid silently changing bases.

For the lower, project the reference of any pure purification using {P,I−P}. The average opposite-side marginal is unchanged and Rényi entropy S_b is concave for 0<b<1 (concavity of Trρ^b and increasing concave log), so original entropy dominates the selected pure projected branch's entropy perspective, which is ≥constant·g_z(PAP) by normalized rank-two comparison. Sum over pairs and divide by binom(D,2). This is a mathematical inequality only; no physical postselection.

For the upper put ε=1−λmax(A). For small positive ε≤1/(2D), choose i with A_ii≥1/D. If top eigenvector is e, then (1−ε)|e_i|²≥1/(2D). For determinants D_ij=det(P_ij A P_ij), Σ_(j≠i) D_ij=(A−A²)_ii≥ε/(2D). Each pair containing i has larger eigenvalue u≥1/(2D), u≤1. Rank-two g_z≥c u^(1−b)v^b=c u^(1−2b)D_ij^b≥c_D D_ij^b. Sum and use Σ D_ij^b≥(Σ D_ij)^b to get F_z≥c_D ε^b. But S_b≤(D−1)^(1−b) ε^b/(1−b) by concavity of residual eigenvalue powers and ln(1+x)≤x. Away from purity compactness applies: F_z continuous and strictly positive on ε≥1/(2D), since Σ D_ij=(1−Tr A²)/2≥ε/2. At pure states both zero. This proves upper. At the critical z=1/2 only the UPPER S_(3/4)≤K_D F_(1/2) is needed; it follows from exactly the same argument because critical g has an extra factor comparable to 1+ln(u/v)≥1. Do not assert the reverse critical comparison without that logarithm.

For any fixed pair P in the reference, mathematical projection commutes with all physical instruments and gives a subnormalized pure vector of Schmidt rank≤2. Conditional on each history, its current real physical Schmidt support is known before fresh O(D). Section4 therefore yields the exact conditional expectation
E_actual[g_z(Pρ^R_(t+1)P)|past]=Γ(z) g_z(Pρ^R_tP).
This includes unnormalized pair weights by g homogeneity and the full-state actual Born probabilities. Rank-zero or rank-one pair contributes zero; if pair support shrinks further it cannot expand under efficient physical Kraus. Sum over the fixed coordinate pairs and iterate:
E F_z(ρ^R_t)=Γ(z)^t F_z(ρ^R_0).
The initial fixed basis diagonalizes the real mixed ρ^R_0, so F_z initially positive. For -1<z<1/2 the two-sided entropy comparison gives exact root Γ_b, b=(1+z)/2, and constant-factor mean bounds. Physical posterior and reference posterior spectra agree on each pure conditional branch.

## 6. Critical tilted measure proves freezing for EVERY order at or above 3/4

For α≥3/4, upper S_α≤S_(3/4)≤K_D F_(1/2) (Rényi order monotonicity and Section5 critical upper). Thus limsup temporal root ≤Γ_c. We prove matching lower, not by a false constant-factor critical entropy comparison (g_crit includes a logarithm), and not by Jensen raising Γ_c to a larger fixed power.

Fix a single coordinate pair P with both initial eigenvalues positive. Write A_t=Pρ^R_tP, and define G_t=g_(1/2)(A_t). The exact conditional multiplier gives E_actual G_t=Γ_c^t G_0>0 for Γ_c>0. Introduce a probability measure on full Born histories through time t by tilting the actual law with the normalized density G_t/(Γ_c^t G_0). Denote it by P_t^*. It is an auxiliary mathematical change of measure, no physical postselection. Under this law A_t rank2 almost surely. Let its eigenvalues u_t≥v_t>0 and radial variable x_t=.5 ln(u_t/v_t). For δ∈(0,1/2), the exact conditional law for z=1/2−δ yields
E_t^* [g_(1/2−δ)(A_t)/g_(1/2)(A_t)]
=(Γ(1/2−δ)/Γ_c)^t [g_(1/2−δ)(A_0)/G_0].
This equality uses the fact that if G_t=0 then every g_z on that pair also vanishes (rank≤1); the tilt numerator has no missing mass.

By Section3 the integrand ratio is ≥c_δ e^(δ x_t)/(1+x_t). For all sufficiently large x (depending on δ), this is at least c'_δ e^(δ x/2). Fix ε>0. On x_t≥ε t for large t, exponential Markov therefore gives
P_t^*(x_t≥ε t)
≤ C(ρ_0,δ) exp{t[ln(Γ(1/2−δ)/Γ_c)−δε/2]}.
Because Γ analytic and even around 1/2, choose δ>0 small enough (fixed after ε) that ln ratio≤δε/4. Then this probability tends to zero exponentially in t. Thus radial x_t/t→0 in the tilted measure. This is the exact critical-tilt step; no central-limit, Lyapunov rate or approximation is assumed.

By principal interlacing, the second largest eigenvalue of full reference state ρ^R_t is at least v_t, so 1−λmax(ρ^R_t)≥v_t. For every α≥3/4 including ∞ use S_α≥S_∞=−ln λmax≥1−λmax≥v_t. On rank≤1 projected pair this bound is trivially zero. Section3 gives
v_t/G_t ≥ c exp(−x_t/2)/(1+x_t).
Integrating over actual trajectories, or equivalently the G_t tilt on its positive support, yields for any fixed ε>0:
E S_α(ρ_t) ≥ E_actual v_t = Γ_c^t G_0 E_t^*(v_t/G_t)
≥ Γ_c^t G_0 · c e^(−ε t/2)/(1+ε t) · P_t^*(x_t≤ε t).
(The equality with v_t uses v_t=0 when G_t=0.) Since the probability tends to1, temporal root liminf≥Γ_c e^(−ε/2). Let ε↓0 to obtain ≥Γ_c. This matches the upper for every α≥3/4, including the non-logarithmic critical entropy and min entropy. The two-sided bounds do not assert a uniform constant prefactor or exact powers of t at critical order. The special Γ_c=0 and1 cases were addressed above.

## 7. Hartley endpoint, spectrum monotonicity, projective real beta formula

For Hartley a=0, generic fresh Haar orthogonal rotations map any fixed real rank-k support through rank-r effect to rank min(k,r) almost surely: Gaussian real frames or nonzero polynomial minors show failure has measure zero. Actual Born weighting preserves these null sets. Thus if initial rank≥2, it stays rank≥2 exactly until first rank-one outcome, apart from null events. Conditional on every prior state, averaged actual outcome probabilities over fresh Haar O(D) equal Tr E_y/D by orthogonal twirl of real symmetric prior (indeed Haar orthogonal average scalar). Hence survival probability through t steps is Γ_0^t, and ln2 times this ≤E ln rank≤lnD times this. This proves Hartley root, including iid random known instruments via mean Γ_0.

For z approaching −1 from above, g_z(B)→Tr B/2 for rank2 B and remains zero for singular B by extension; dominated convergence and real Haar frames give Γ(z)→Σ_rank E≥2 TrE/D=Γ_0. This agrees with Hartley. For x>0, φ_z is strictly convex in z: differentiate its expression ∫ e^(−z ln||Sv||²), second derivative positive because ||Sv||² is not identically1 for distinct determinant-normalized singular values. Symmetry z↔1−z means derivative zero at1/2, hence φ_z strictly decreasing on z<1/2. For x=0 it is constant1. If a nonscalar rank≥2 effect occurs, a real Haar 2-frame has compressed B positive and unequal eigenvalues with positive probability (choose two eigenvectors with different eigenvalues, perturb if one eigenvalue zero to retain generic rank2). Conversely if all nonzero effects scalar or rank1, every contribution g_z(B) is constant in the relevant parameter. Thus in the nontrivial case Γ(z) strictly decreases on (−1,1/2), and so root decreases in α∈[0,3/4], continuously through α0. Holomorphic Γ near critical and symmetry give derivative zero and second derivative strictly positive in nontrivial case, because the integral of positive second derivatives on the nondegenerate compression event remains positive. Actual root for α≥3/4 is constant by Section6; since z=2α−1 below critical, the left second derivative in α is 4Γ''(1/2)>0, right second derivative zero. This proves C¹ but not twice differentiable freezing exactly at order3/4, in stated nontrivial class.

For a real rank-r projector P, X=||Pu||² has Beta(r/2,(D−r)/2) law from real Gaussian squared coordinates. Conditional on first column u, W is squared projection of uniform w in u^⊥ onto the (r−1)-dimensional subspace range P∩(Pu)^⊥; its Beta((r−1)/2,(D−r)/2) law is independent of u. For 2≤r<D the moment factors therefore yield the explicit gamma formula in Section1; r=D gives X=W=1 and formula agrees, r=1 W=0. Summing these effects gives Γ_b for 0<b≤3/4. For any a>3/4 use b=3/4, not b=a. In particular for equal-rank projectors the real fixed-D annealed temporal coefficient generally differs from the complex Haar von Neumann coefficient; the two symmetry classes have distinct freezing orders.

## 8. Primary priority comparison and limitations

Gerbino–Kim–Giachetti–De Luca–Turkeshi, Universal purification dynamics in real non-unitary quantum processes, arXiv:2603.10751, primary PDF particularly Eqs.11–12 and Sections II/III, studies Born and forced symmetry-class purification universality (unitary/orthogonal), Gaussian and continuous weak monitoring, in simultaneous large-time/large-Hilbert-dimension scaling. This is centrally relevant prior, fully credited. Our theorem is fixed finite D before t→∞, arbitrary efficient real instrument under fresh global orthogonal Haar, exact full Rényi root and freezing order3/4 derived by a critical tilted measure. It neither replaces nor disputes their scaling functions. De Luca–Liu–Nahum–Zhou arXiv:2312.17744 primary similarly treats large-time/dimension Born versus independent-product universality. Bulchandani–Sondhi–Chalker arXiv:2312.09216 explicitly excludes Born-weighted entropy averages in its global Haar Lyapunov study; Fidkowski–Haah–Hastings arXiv:2008.10611 analyzes actual purity and purification timescale. The earlier complex Haar exact root theorem is separately audited. Classical spherical identities/projective Jacobians, geometric/harmonic mean concavity and beta laws are not claimed novel.

Focused primary searches for a real-monitored-Haar Rényi order3/4 freezing result did not recover the exact arbitrary-instrument theorem; historical priority still unconfirmed and external specialist review necessary. No complex-state restriction removed, no native real spatial result asserted in this note, no fixed-q local transition or positive-phase passive memory lifetime.
