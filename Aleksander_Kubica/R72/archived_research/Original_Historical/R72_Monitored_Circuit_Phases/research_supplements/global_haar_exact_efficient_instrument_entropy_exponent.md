# Exact annealed entropy exponent for globally Haar-scrambled efficient instruments at finite dimension

Written proof, December 24, 2026. This is a global-Haar finite-dimensional theorem, not a native spatial monitored-circuit lifetime result. It is a consequence and extension of the independently audited rank-two potential and spectral principal-compression method in /agent_notes/quantum_dec24_native_high_monitoring_exact_leading_rate_326.md, Section 7. No Lean formalization or external priority guarantee. Use natural logarithms.

## 1. Exact statement

Fix D≥2 and a finite efficient instrument on C^D: one Kraus operator K_y:C^D→C^D for each retained outcome y, with effects E_y=K_y† K_y and Σ_y E_y=I. At each step apply an independent global Haar U(D), then this instrument, retaining the gate/outcome; condition using actual Born probabilities. An instrument may be classically randomized iid independently of the fresh Haar and past, provided its realized identity is retained. Let ρ_t denote the conditional physical state from any fixed initial mixed density ρ_0 of rank≥2. Define, for a single instrument,

γ = [D − Σ_(y:E_y≠0) E_u (u† E_y² u)/(u† E_y u)]/(D−1),

where u is uniform on the complex unit sphere of C^D, and zero effects are omitted. A nonzero effect has positive denominator almost surely. In the iid case replace γ by the mean of this scalar over the independently sampled instrument.

Then 0≤γ≤1. There exist positive finite c_D,C_D depending only on D such that

c_D G_D(ρ_0) γ^t ≤ E S(ρ_t) ≤ C_D G_D(ρ_0) γ^t

for all integer t≥0, where G_D(ρ)=Σ_{i<j} g(λ_i(ρ),λ_j(ρ)), with zero eigenvalues padded and g(a,b)=ab ln(a/b)/(a−b) continuously extended. Therefore for every fixed initial mixed ρ_0, the exact temporal root limit is

lim_(t→∞) (E S(ρ_t))^(1/t)=γ.

If γ=0, all entropy is gone after one step almost surely; if γ=1, there is no entropy loss at all. Pure initial states remain pure and have mean entropy identically zero; their root is zero, not generally γ.

For deterministic sequences of instruments on the same D-dimensional system, or independent classically randomized instruments with time-dependent laws, the same estimates hold with ∏_{s=1}^t γ_s instead of γ^t. No claim of this multiplicative formula for choices that anticipate the current fresh Haar or depend on the instrument's private outcomes; adaptive predictable choices have a conditional moment formula but not a predetermined product in general.

The single-projection lemma below permits any finite rectangular K_y:C^D→C^(D_out), since only input effects matter. The repeated theorem is stated on a fixed D-dimensional physical system. If the output Hilbert size changes between steps, fresh Haar must act on the actual next input space; constants and state-rank bookkeeping need to be handled separately. No fixed-D formula is asserted for arbitrary changing dimension without specifying such a schedule.

## 2. One Kraus-effect exact rank-two integral

Use g from the audited native proof. For a fixed 2D input subspace W (isometry C²→C^D), let F=K U W, B=F†F. Right Haar invariance gives conjugation invariance of B; 0≤B≤I. If rank E≥2, B is positive definite almost surely (e.g. random two columns from a Gaussian-isometry construction have rank-two projections into the range of E with probability one). If rank E≤1, then every output has rank≤1 so g is zero. For rank≥2, the rank-two determinant-normalized radial integration establishes

E_U g(F A F†)=c(E) g(A)

for every positive 2×2 A, with
c(E)=E_U g(B).
Here g on larger rank≤2 matrices applies to the two eigenvalues including zeros. In detail, for A eigenvalues a exp(±x), B eigenvalues b exp(±y), the normalized output eigenvalues exp(±z) satisfy cosh z=cosh x cosh y+sinh x sinh y V, where V uniform [-1,1]. For φ(x)=x/sinh x, the change of variables gives E_V φ(z)=φ(x)φ(y); multiply sqrt determinants to get multiplicativity and identify c(E) by A=I₂. This also follows by continuity for singular A.

Compute c(E) with A_ε=diag(1,ε), ε↓0. Because A_ε^(1/2) B A_ε^(1/2)≤A_ε and g increases in each eigenvalue, g(FA_εF†)/g(A_ε)∈[0,1]. The largest output eigenvalue tends to B_11>0, and its product with the smaller equals ε detB. Hence the ratio tends to detB/B_11. Bounded convergence gives c(E)=E detB/B_11. For rank-one E the same formula holds with zero numerator; rank zero omitted.

Let u,w be the first two Haar columns in the original D-dimensional space, so B_11=u†E u, B_22=w†E w, B_12=u†E w. Conditional on u, w is uniform on the sphere in u^⊥. Then

detB/B_11 = w† M_u w,
M_u=E−E u u† E/(u†E u)≥0, M_u u=0.

Positivity is the rank-one orthogonal projection removal from E^(1/2), or Cauchy–Schwarz. Its conditional average is Tr M_u/(D−1) because M_u annihilates u. Thus for each effect

c(E)= [Tr E−E_u (u†E²u)/(u†E u)]/(D−1).

This holds also for rank-one E since the ratio equals its sole nonzero eigenvalue=Tr E. For E=0 set c(E)=0. Summing outcomes and using Σ E_y=I yields Σ_y c(E_y)=γ exactly.

## 3. Arbitrary initial rank via spectral principal-compression comparison

Define G_D(A)=Σ_{i<j}g(a_i,a_j) for any positive A on a D-dimensional reference with eigenvalues a_i. It is homogeneous, nonnegative, concave, and increases coordinatewise. There are positive constants k_D,K_D with

k_D G_D(A)≤Tr A S(A/Tr A)≤K_D G_D(A).

Proof at trace one: near purity (largest eigenvalue 1−ε, ε≤1/4), pairs containing the largest eigenvalue are comparable to a_j ln(1/a_j) for j≥2 by the explicit g expression, and remaining pair sum bounded by (D−2)ε/2. Entropy agrees with the tail sum within ε. Away from purity compactness and positivity give comparability. Rank-one equality and homogeneity handle boundaries. Also recall the audited inequality

G_D(A)≤Σ_{i<j}g(A_{ij})

where A_{ij} is the principal compression in ANY fixed orthonormal basis. Its proof is g(a,b)=∫₀∞ [a/(a+s)][b/(b+s)] ds, inverse compression P(A+sI)^−1P≥(PAP+sI)^−1, hence compression of A(A+sI)^−1 dominated by PAP(PAP+sI)^−1; PSD determinant monotonicity, sum principal determinants=trace wedge², integrate. Conversely, each g(A_{ij})≤G_D(A) by eigenvalue interlacing and monotonicity in the two eigenvalues. Thus Σ_{i<j}g(A_{ij})≤binom(D,2)G_D(A). These statements hold also for a reference rank less than D, padded with zeros.

For the one-step upper bound at full normalized prior ρ, diagonalize it and use its eigenbasis as input Schmidt coordinates. For actual outcome y, the unnormalized reference posterior has (up to a transpose that does not alter eigenvalues) matrix
A_y=√ρ U† E_y U √ρ.
Its trace p_y is the actual Born probability. Spectral principal comparison in the fixed incoming eigenbasis gives
G_D(A_y)≤Σ_{i<j} g((A_y)_{ij}).
Each pair on the right has law of Section 2 with the corresponding 2×2 input eigenvalues. Therefore
E_U Σ_y p_y G_D(A_y/p_y)=E_U Σ_y G_D(A_y)≤γ G_D(ρ).
Reference and physical normalized posterior spectra agree since the instrument is efficient and the conditional purification stays pure. Iterating (conditioning on the past and using fresh Haar) yields E G_D(ρ_t)≤γ^t G_D(ρ_0).

For the lower choose a reference purification of ρ_0, whose support has dimension ≤D, and fix one eigenbasis of that initial reference support, padding with zero basis states. Keep these SAME reference-coordinate pair projections throughout all future branches. For any fixed pair P, the projected reference matrices P A_y P are precisely the updated subnormalized states of a pure projected joint branch (because reference projection commutes with physical Kraus operators). Conditional on each prior history, the rank-two projected joint vector has a Schmidt pair in physical space, possibly with smaller rank and not normalized. Haar is fresh relative to that history, so Section 2 applies to that pair. Homogeneity cancels the full-state Born weight:
E_actual[g(P ρ^R_(t+1) P)|past]
=E_U Σ_y g(P A_y P)
=γ g(P ρ^R_t P).
Here A_y refers to the unnormalized reference posterior in the fixed reference basis; using Schmidt coordinates for the projected pure vector affects only a two-dimensional unitary and not g. Rank-zero/one projections contribute zero. Summing over all fixed reference pairs and iterating yields
E Σ_{i<j} g(P_ij ρ^R_t P_ij)=γ^t Σ_{i<j}g(P_ij ρ^R_0 P_ij)=γ^t G_D(ρ_0).
Interlacing lower from earlier gives E G_D(ρ_t)≥γ^t G_D(ρ_0)/binom(D,2). Combine entropy comparison to establish the exact result with c_D=k_D/binom(D,2), C_D=K_D. In particular the rank-two case has a single pair and exact potential equality at every step; the general-rank entropy result is two-sided constant-factor, not an exact equality for mean entropy at finite t.

Independent time-dependent or iid randomized known instruments condition on their identity before applying this derivation. In the iid case averaging replaces γ by its mean; in the deterministic/time-dependent independent case the coefficient product follows recursively. Positivity of γ and G_D(ρ_0)>0 for initial rank≥2 gives the root exponent for fixed D.

## 4. Extremes and examples

For any nonzero effect E and u with positive denominator, u†E²u/(u†E u)≥u†E u by Cauchy–Schwarz. Sum across outcomes to see Σ ratio≥1, so γ≤1. Also all individual c(E)≥0 via the positive matrix M_u; hence γ≥0.

Equality γ=1 holds iff every nonzero E_y is a scalar multiple of I. Indeed the nonnegative gap in the ratio inequality must vanish almost surely for every y, forcing E_y u proportional to u for almost every Haar u. By continuity this is possible only if E_y is scalar (a non-scalar Hermitian operator has a finite union of proper eigenspaces). Conversely scalar effects give γ=1 and every nonzero K_y is a scalar times a unitary on the fixed D-dimensional system, so each outcome's state has the same entropy as the prior.

Equality γ=0 holds iff every nonzero effect has rank one. For nonzero E, M_u can be represented E^(1/2)(I−|e_u〉〈e_u|) E^(1/2), where e_u=E^(1/2)u/||E^(1/2)u|| is a unit vector in the support of E. Its rank is rank E−1, so Tr M_u>0 whenever rank E≥2. Thus c(E)=0 iff rank E=1, and the sum γ vanishes exactly when all outcomes purify every input. In an iid random instrument mixture, mean γ=0 or1 forces the corresponding extreme almost surely.

For projective instruments with m nonzero orthogonal projections summing to I, each nonzero E_y is a projection, so E_y²=E_y and every ratio equals1 almost surely. Thus

γ=(D−m)/(D−1).

The exact annealed exponent depends only on the number of nonzero projectors, not their ranks. No measurement (m=1) gives γ=1; complete rank-one measurement (m=D) gives γ=0. A projective measurement with unequal ranks obeys the same law.

For the global-Haar toy with D=d^L, independent Bernoulli site monitor probability p, number M~Bin(L,p) of monitored sites and d^M projective outcomes, averaging yields
γ_L = [d^L−(1−p+pd)^L]/(d^L−1),
1−γ_L = [(1−p+pd)^L−1]/(d^L−1).
For fixed 0<p<1, −(1/L)ln(1−γ_L)→−ln[p+(1−p)/d]. The exact fixed-L temporal root agrees with the leading exponent a_0 of the absolute purification threshold in the earlier global toy theorem; our constants depend on D and no new growing-D positive-density memory statement follows directly. For a fixed nonzero number M of monitored sites, γ=(D−d^M)/(D−1) and 1−γ=(d^M−1)/(D−1). The dimension-dependent factors are exact, not a large-D approximation.

For a weak two-outcome qubit measurement E_±=(I±η Z)/2, 0≤η≤1, D=2, the ratio in the formula under a uniform Bloch coordinate x∈[-1,1] is [1+η²±2η x]/[2(1±η x)]. Summing and integrating gives
γ = (1−η²) atanh(η)/η,
with continuous endpoint values γ(0)=1, γ(1)=0.
Indeed ratio sum=2−(1−η²)[1/(1+η x)+1/(1−η x)]/2; expectation of each inverse is atanh(η)/η. This illustrates a nonprojective exact strength law.

## 5. Primary literature and prior internal results

Bulchandani–Sondhi–Chalker, Random-matrix models of monitored quantum circuits, arXiv:2312.09216v2 (J. Stat. Phys. 2024), primary PDF inspected. Section II D Eq. 26 gives fixed-count projective Lyapunov inverse purification time 1/(M−1)−1/(D−1), where M is retained dimension. The authors explicitly distinguish this from Born-weighted entropy; Section IV p.33 states that they do not compute Born-rule weighted Rényi entropy averages. The present projective equal-rank case m=D/M has exact *annealed mean von Neumann entropy* logarithmic decay −ln[(D−D/M)/(D−1)], not that Lyapunov inverse time. Both are of order 1/M in the large-D, M≪D regime, but exact finite-D quantities differ. Do not claim their result is wrong.

Fidkowski–Haah–Hastings, How Dynamical Quantum Memories Forget, arXiv:2008.10611v3, Quantum 5 382 (2021), primary PDF inspected. They analyze actual Born purity and its fluctuations for global rank-D/2 projections, including scaling of purification time of order D and a Brownian approximation to low-rank spectrum dynamics. Appendix A proves expected entropy and square-root-purity monotonicity. Credit these prior results, not a new claim of exponential-in-system-size purification time. Their analysis does not give the above arbitrary efficient finite-instrument exact annealed von Neumann root formula by the inspected sections.

Beenakker, arXiv:2501.11085, addresses entropy and singular-value moments of products of truncated random unitary matrices in large-D, weak-truncation double scaling, not the fixed-D Born-averaged theorem. The rank-two spherical identity and harmonic means are established mathematics; novelty, if confirmed, is the exact annealed exponent and arbitrary efficient effect formula obtained from them. Focused primary search did not identify the exact formula; external priority remains unconfirmed.

Earlier internal R72 global Haar fluctuating-mask result, /agent_notes/quantum_dec24_global_haar_fluctuating_mask_exponent_326.md, gives the exact positive-rate passive memory large-deviation exponent A(r,p), mean entropy density curve, and absolute purification threshold in growing L. The zero-rate exponent a_0=−ln[p+(1−p)/d] exactly agrees with the log gap above. That earlier result retains its stronger growing-L uniform guarantees; this theorem instead determines the exact fixed-D temporal exponent for every efficient instrument, any initial mixed state, including unequal projective ranks and weak effects. No local-Haar threshold or native passive memory theorem follows.

## 6. Uniform fixed-logical-dimension passive recovery criterion

This section strengthens the dimension bookkeeping only for a FIXED logical dimension K≥2. Allow the physical D≥K and efficient instrument (possibly iid random known instruments) to vary along a sequence of experiments, and let t≥0 be the deterministic storage horizon in each. Encode the K-dimensional logical system by an arbitrary fixed initial isometry into C^D. Use a maximally entangled input with a K-dimensional reference R; the initial reference marginal is π_K=I_K/K and the joint state remains pure conditional on the complete recorded Haar/instrument/outcome history. No feedback or intermediate recovery is used. Denote the one-step coefficient for each experiment (mean over the iid instrument law if applicable) by γ as above.

For every such sequence, the following equivalence holds:

There exist terminal decoders on the physical output plus complete classical record whose averaged entanglement fidelity tends to one if and only if γ^t→1.

Equivalently, with horizons integer t, the latter is t(1−γ)→0; for t≥1 use 1−γ^t≤t(1−γ) and γ^t≤exp(−t(1−γ)), with trivial t=0 convention. If γ^t→0, the expected physical entropy of the encoded maximally mixed logical input's conditional posterior tends to zero. The same assertions use ∏_sγ_s for the time-dependent independent schedules in Section 1. This is a fixed-K result, not an assertion of positive-rate logical K growing with D.

Proof: all conditional reference states act on the same fixed K-dimensional space, even if physical dimension D grows. The exact pair law in Section 2 uses the current physical D and hence its γ, but all entropy/potential comparison constants in Section 3 can now be chosen with K in place of D, independent of ambient D and of the initial embedding. Fix any orthonormal reference basis and let
F(ρ)=Σ_{i<j} g(P_ij ρ P_ij),
G_K(ρ)=Σ_{i<j}g(λ_i(ρ),λ_j(ρ)).
Both are continuous on normalized K-dimensional density matrices. Each is bounded above by M_K=(K−1)/2 since g(A)≤Tr A/2; equality for g occurs exactly when its two eigenvalues coincide (including zero matrix). Thus F(ρ)=M_K iff every principal pair compression is a scalar 2×2 matrix, which forces all offdiagonal entries zero and all diagonal entries equal. This means ρ=π_K. Also G_K(π_K)=M_K.

By exact propagation of the fixed projected reference pairs (Section 3), E F(ρ^R_t)=M_K γ^t, and by the spectral comparison upper E G_K(ρ^R_t)≤M_K γ^t. Because K is fixed, the compact set {ρ : (1/2)||ρ−π_K||_1≥ε} has a strictly positive minimum deficit M_K−F(ρ) for every ε>0 for which that set is nonempty. Therefore γ^t→1 implies the probability of each such deviation tends to zero by Markov, and then E δ_t→0 for δ_t=(1/2)||ρ^R_t−π_K||_1∈[0,1]. This proves actual reference decoupling from the complete classical record, a uniform-in-D assertion because compactness uses only K.

For each conditional pure joint RQ state in the actual record, Uhlmann's theorem yields a local isometry on the physical Q to a K-dimensional recovered logical register plus ancillary space, with conditional overlap fidelity to the target maximally entangled reference/logical state (times an auxiliary vector) at least the squared fidelity F_sq(ρ^R_t,π_K)=||√ρ^R_t √π_K||_1²≥(1−δ_t)². The physical input dimension D≥K presents no obstacle: choose ancillary output large enough for an isometry and the desired purification. Discard the ancillary register to obtain a CPTP conditional decoder. Such decoders may be chosen as functions of the complete record; for example one may select measurable Schmidt isometries by a deterministic eigenbasis rule, or maximize to arbitrarily small tolerance over a finite net of Stinespring isometries at each fixed D,K. Averaging conditional channel outputs defines a single recovered logical channel with classical-record-conditioned decoder; its entanglement fidelity (squared overlap with pure maximally entangled target on the chosen test input) is the mean conditional fidelity, at least E(1−δ_t)²≥1−2Eδ_t→1. This is an average actual-Born entanglement fidelity, not a claim of worst individual rare record recovery.

Conversely, if any such averaged terminal decoder has entanglement fidelity→1, write F_y=〈Φ_K|ω_y|Φ_K〉 for its conditional logical/reference output. The decoder acts only on Q and record; the conditional reference state is still ρ^R_t. Fuchs–van de Graaf and partial trace contraction give δ_t≤√(1−F_y). By Jensen Eδ_t≤√(1−E F_y)→0. Continuity of G_K on the fixed compact reference density space and boundedness imply E G_K(ρ^R_t)→G_K(π_K)=M_K>0. Since E G_K(ρ^R_t)≤M_K γ^t and γ≤1, necessarily γ^t→1. This proves the equivalence, including arbitrary record-dependent decoder. If γ^t→0, the entropy upper with K-dimensional comparison constants gives E S(ρ_t)≤K_K M_K γ^t→0; conditional reference and physical spectra agree. No claim at intermediate γ^t limit of a specific exact entropy curve or strong converse.

For example, for global Haar on D=d^L with Bernoulli projective site monitoring, 1−γ_L exactly equals [(1−p+pd)^L−1]/(d^L−1). This reproduces the earlier internal fixed-K exponent a_0=−ln[p+(1−p)/d] and supplies the exact finite-size coefficient criterion t(1−γ_L), as well as its extension to arbitrary efficient instruments. It does not replace the prior growing-logical-rate theorem or establish a native spatial-circuit lifetime. For fixed K, one may also convert vanishing average entanglement infidelity of the recovered logical channel to vanishing diamond error by finite-dimensional Choi norm equivalence, if desired; the theorem's stated figure of merit remains entanglement fidelity.
