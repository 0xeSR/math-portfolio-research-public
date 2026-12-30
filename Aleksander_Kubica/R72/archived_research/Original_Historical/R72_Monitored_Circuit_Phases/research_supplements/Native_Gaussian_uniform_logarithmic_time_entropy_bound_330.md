# Uniform quantitative entropy and logical-size/time tradeoff in native monitored Gaussian circuits

December 25, 2026. Candidate general quantitative strengthening of previously audited qualitative zero entropy-density theorem (326) and graph-diameter purification bound (326). Native proper Gaussian SO(4) Haar nearest-neighbor matchgates, not ordinary U(4) Haar. Actual Born trajectories, all gate controls/masks/outcomes retained. Independent audit requested.

## 1. Statement

Consider L fermionic modes in an open 1D chain or even cyclic ring, alternating nearest-neighbor matchings, independent Haar SO(4) proper Gaussian gate per matched pair each layer. Unmatched sites idle. After each layer each site independently measured in occupation basis with probability p∈(0,1), projectively; full actual record. Let q=1−p, r=q^4/16, α=−ln r>0. For any initial Gaussian mixed physical state and any integer 1≤b≤L, put T=2b+1, a_b=p r^T/(4b²). Let τ_t=Tr(I+M_t²) be actual physical covariance impurity, M real antisymmetric. Then
E τ_t/L ≤ min(2, 2 ceil(L/b)/L + 2 exp[−a_b floor(t/T)]) ≤ min(2,4/b+2 exp[−a_b floor(t/T)]).
No limits or large-L approximation in this inequality.

For fixed p choose b=min(L,max(1,floor(ln(t+2)/(4α)))). Uniformly in L≥2 and integer t≥0,
E S(ρ_t)/L ≤ C_p [ln(e v)/v], v=min(L,max(1,ln(t+2))),
with entropy in nats. In particular for t→∞ with ln t=o(L), density decays at least O_p(ln ln t/ln t), and at any exponential-in-L horizon t≥e^(θL), θ>0 fixed, mean entropy is O_{p,θ}(ln L). This last bound is not full purification; separate graph-diameter result gives entropy→0 at sufficiently large exponential horizons.

For maximally mixed initial π, the actual recorded channel has ordinary independent-use Q=P equal E S(ρ_t)/ln 2 (bits), because full Pauli conjugation covariance makes the input-entropy objective maximized at π. Thus exact capacities satisfy the same uniform density upper. For arbitrary CPTP encoder of K-dimensional logical reference and arbitrary final full-record decoder,
F_ent≤min(1,R/K)+2 sqrt[E_π S(ρ_t)/ln R]
for any integer 2≤R≤2^L, and in particular if ln K≫L ln(e v)/v then F_ent→0 along any growing-size/time sequence (choose R≈√K). At t=e^(θL), every superpolynomial logical dimension is excluded in the sense ln K/ln L→∞, with fidelity→0. No assertion about fixed K or polynomial K at this time, no ordinary Haar result. p=1 trivial pure outputs after one layer; p=0 excluded.

## 2. Gaussian reference impurity and wedge Bessel system

Purify any Gaussian mixed physical state by Gaussian reference of at most L modes (append inactive pure modes to use L), so every actual nonzero conditional full trajectory is pure Gaussian. Write covariance blocks M_R,M_Q and real reference/physical cross covariance X, columns x_i indexed by 2L physical Majoranas. Pure joint covariance squares to −I, so D=XᵀX=I+M_Q² and XXᵀ=I+M_R²; 0≤D≤I. Therefore τ=Tr D=2L−||M_R||_F².

At a chosen window start and for each unordered pair i<j of physical coordinates define reference decomposable wedge v_ij=x_i∧x_j, w_ij=||v_ij||. In ordinary orthonormal wedge basis over reference coordinate pairs, associate the Hermitian reference even bilinear
A_ij=Σ_{a<b}(v_ij)_{ab} i γ_a γ_b.
This is an unnormalized mathematical witness, not a performed extra operation. If w>0, v=w u∧v' for orthonormal u,v', so A=w iγ(u)γ(v'), norm w≤1. For physical B_ij=iγ_i γ_j, Wick gives connected covariance ⟨A_ij B_ij⟩−⟨A_ij⟩⟨B_ij⟩=±w_ij² (fixed orientation sign irrelevant). Indeed cross contractions for normalized plane observable have oriented wedge determinant ±w, multiplying by witness norm w gives ±w². Reference and physical even bilinears commute.

Crucially all these witnesses together obey a Bessel inequality. The physical coordinate wedge vectors e_i∧e_j form an orthonormal basis, and v_ij=(∧²X)(e_i∧e_j). Since ||X||op≤1, ||∧²X||op≤1 by singular values. For ANY real antisymmetric matrix Δ on reference covariance coordinates, identify its independent upper-triangle entries z=(Δ_ab)_{a<b}. Then
Σ_{i<j∈selected} |Σ_{a<b}(v_ij)_{ab} Δ_ab|² ≤ ||z||²=½||Δ||_F².
This holds for arbitrary distinct physical coordinate pairs, even overlapping within a block; no assumption corresponding reference planes orthogonal. It is pointwise for each actual later covariance change and any subset of distinct selected pairs, with witnesses fixed from window start.

## 3. Exact coarse-record propagation for each witness

Use the previously audited graph-diameter squared-routing lemma, recalled here to fix actual-Born and overlapping witness scopes. For one initial reference witness A=A_ij, define vector ξ over physical coordinate pairs (a,b) of connected covariances with iγ_aγ_b. At window start |ξ_(i,j)|=w² by Wick. Retain all random gate controls through next T layers, average/forget all intermediate masks and outcomes; additionally retain only the final selected terminal site's mask and its parity outcome if measured (ignore other final masks/outcomes). This is a coarse graining of FULL actual protocol, not omitting physical measurements or conditioning on artificially chosen gate paths. Averaged occupation channel at a site is (1−p)id+p/2(id+Ad_Z). Physical bilinear has attenuation 1 if both coordinates on one site and q² if distinct sites after all mask averaging. Connected covariances iterate linearly by exterior-square gate rotation and this damping, because reference marginal is unchanged by nonselective operations. Coarse joint state need not be Gaussian; Wick used only at window start.

For Haar SO(4) local gate, its exterior-square coordinate sector within one gate has dimension6; pair across two matched gates has dimension16; idle sectors smaller. Determinant-positive signed permutations act transitively on the respective coordinate labels up to sign, including both parts of SO(4)'s exterior split, so Haar invariance and preservation of sector squared norms make each coordinate's expected square exactly sector total divided by sector dimension. Independent gate layers therefore give nonnegative expected-square redistribution (probability at least1/16 per allowed coordinate transition) followed by damping squared at least q^4. No cross-coordinate cancellation in this expectation recursion. For i,j in a contiguous block of ≤b sites, route one coordinate along the path to the other's site, waiting at most2 layers for each matching edge, keep other coordinate in place, choose distinct terminal Majoranas, and pad by stays. All transitions allowed in their sectors, including when they share a gate. Thus within T=2b+1 layers,
E_gate ξ_final,local² ≥ r^T |ξ_initial,(i,j)|² = r^T w_ij^4.
This holds for every fixed witness from window start. Terminal site choice can differ across pairs and depend on start covariance solely for analysis; no physical control, gate, mask or record changed. Overlapping coarse analyses are allowed.

Given gate controls and terminal site monitored, parity outcome y± has probability (1+yβ)/2, where β is coarse prior parity expectation. Conditional change in A expectation is y ξ/(1+yβ) by commuting reference observable. Weighted squared change is ξ²/(1−β²)≥ξ² for |β|<1; for |β|=1, ξ=0 and contribution zero. Terminal mask probability p independent. Thus expected squared change of reference A under this pair-specific coarse record is ≥p r^T w^4.

Let Δ_full=M_R^full−M_R start be actual FULL record reference covariance change. The corresponding change Z_ij=Σ(v_ij)_ab Δ_full,ab in A expectation has conditional mean upon that pair's coarse record equal to its coarse expectation change, because covariance/observables linear and coarse Born conditioning is averaging full states. Jensen gives E |Z_ij|²≥p r^T w^4. This bound can be summed over all selected pairs even though their coarse sigma-fields differ: each inequality is separate, then pointwise Bessel applies to the COMMON full Δ_full. There is no requirement the coarse witnesses be performed jointly or their records independent.

Reference covariance is a martingale under any fully recorded efficient physical evolution, so E||M_R^full||_F²−||M_R||_F²=E||Δ_full||_F². Since full conditional joint remains pure Gaussian, τ−E τ'=E||Δ_full||_F². Bessel yields the stronger inequality ≥2p r^T Σ w^4; use conservative
τ−E τ' ≥ p r^T Σ_{selected} w_ij^4.

## 4. Local block sum and uniform recurrence

Partition chain/ring into consecutive blocks of length ≤b, number m=ceil(L/b); selected pairs are ALL distinct within-block physical coordinate pairs. For block B put D_B=X_BᵀX_B and u_B=Tr D_B≤2b. Its wedge identity
Σ_{i<j in B} w_ij² = [u_B²−Tr D_B²]/2 ≥(u_B²−u_B)/2
uses 0≤D_B≤I. There are ≤2b² pairs. Cauchy gives
Σ_{i<j in B} w_ij^4 ≥ (u_B²−u_B)²/(8b²) ≥ u_B/(4b²) if u_B≥2,
since u²−u≥u²/2 and u⁴≥8u there. For u_B<2 discard nonnegative contributions (the intermediate lower square formula need only used for u≥2). Sum over large blocks, whose total mass≥(τ−2m)_+, to get
Σ_selected w_ij^4 ≥ (τ−2ceil(L/b))_+/(4b²).
Combining §3 gives conditional window drift
E[τ_next | start] ≤ τ − a_b (τ−2ceil(L/b))_+,  a_b=p r^T/(4b²).
All constants independent L except partition cutoff; b may depend on chosen horizon but fixed throughout its proof. The construction works starting at either matching parity; T odd irrelevant because wait bound period2.

Applying at successive windows, Jensen of positive part gives m_{k+1}≤ m_k−a_b(m_k−2ceil(L/b))_+ for m_k=Eτ. Hence m_{k+1}≤(1−a_b)m_k+a_b 2ceil(L/b). Here 0<a_b<1. With m_0≤2L, solve
m_k/L≤2ceil(L/b)/L+2(1−a_b)^k≤2ceil(L/b)/L+2e^(−a_b k).
Mean τ nonincreasing at every leftover layer by the same reference martingale variance and pure covariance identity. Set k=floor(t/T), cap by2. For b≤L, ceil(L/b)≤2L/b gives stated bound.

## 5. Time and entropy

If covariance singular mode values ±iν_j, 0≤ν≤1, τ=2Σ(1−ν_j²). Binary minority probability z_j=(1−ν_j)/2≤(1−ν_j²)/2, so Σ z_j≤τ/4. Using h(z)≤z ln(e/z) and concavity/monotonicity on relevant interval yields S≤(τ/4) ln(8eL/τ) (deliberately conservative). Continuous zero convention. Jensen in τ gives same bound with Eτ. Pick b=min(L,max(1,floor(ln(t+2)/(4α)))). For sufficiently large t depending only p, b≤ln(t+2)/(4α), so r^T=e^(−α(2b+1))≥e^(−α)(t+2)^−1/2. Also floor(t/(2b+1))≥c t/b for large t. Thus a_b floor(t/T)≥c_p sqrt(t)/b³. Since b≤C_p ln(t+2), uniformly in L this exponent eventually exceeds ln b, and the exponential residual≤1/b. Therefore Eτ/L=O_p(1/b), and entropy density O_p(ln(e b)/b). For smaller t or b=1 use entropy≤L ln2, absorb constants into the displayed v formulation (b comparable up to p-dependent constants to min(L,max(1,ln(t+2)))). This proves the uniform rate and exp(θ L) consequence.

## 6. Native full-record capacity and arbitrary logical codes

For any fixed duration the efficient recorded channel with all random controls and outcomes has Q=P=max_ρ E_ρ S(posterior)/ln2 by the audited efficient channel capacity theorem. The objective is concave in input by entropy perspective (each unnormalized conditional map linear). It is invariant under conjugation by every occupation-basis Pauli word P: in Jordan–Wigner coordinates such P is up to phase a Majorana monomial, so each Majorana is conjugated to itself times sign. Conjugate every local Gaussian gate by P; its supporting four coordinates undergo fixed diagonal O(4) sign matrix conjugation, preserving SO(4) Haar and independence regardless determinant of sign matrix. Conjugate each onsite parity measurement; its outcomes swap signs or stay. Masks unchanged. This is measure-preserving record relabeling, and conditional amplitudes transform as F→P F P† up to irrelevant scalar phases. Thus actual input PρP† record probabilities match ρ under relabeling and posterior entropies identical. Same argument in CAR ring with even local Gaussian operations and occupation parity; Pauli monomials act by Majorana signs. Pauli twirl averages every density to π, so concavity proves π maximizer. No assumption arbitrary input Gaussian; only maximizer π is Gaussian, and previous bound applies. Therefore exact Q=P=Eπ S/ln2 and stated quantitative upper.

For arbitrary CPTP encoder with logical maximally entangled reference, physical average input ρ and conditional joint state may be mixed. For each efficient full record project physical posterior onto largest R eigenvectors, without renormalization. Tail ≤S(ρ_post)/ln R since each eigenvalue beyond R≤1/R (natural logs). Mean tail≤Eπ S/ln R by objective maximization. Gentle projection averaged trace error ≤2 sqrt(mean tail). Each projected joint state has Schmidt number ≤R across reference/physical, and record-conditioned local recovery cannot increase it. Its maximally entangled target overlap ≤its mass times min(1,R/K). Sum and add trace error. This gives the announced fidelity bound without restricting encoder to Gaussian, and R≈√K gives the asymptotic strong-converse logical dimension condition.

## 7. Prior and scope

The graph-diameter route in /agent_notes/Local_Gaussian_graph_diameter_polynomial_purification_326.md already proves exponential-in-distance routing and polynomial purification for logarithmic diameter, using one wedge; /agent_notes/Native_local_Matchgate_zero_density_and_strong_converse_326.md already proves qualitative uniform vanishing entropy density and arbitrary positive-rate strong converse. This proof adds a quantitative size-uniform rate using unnormalized wedge Bessel summation over all block pairs and exact actual coarse/full conditioning. It does not solve fixed-logical-size polynomial purification in 1D or ordinary interacting Haar. Gaussian covariance facts and matchgate monitoring literature (e.g. Fidkowski–Haah–Hastings arXiv2008.10611) remain prior; no priority claim for entropy formula or Haar routing individually. No experimental, Lean or external peer review claim. Independent audit requested.

Independent FULL PASS 326 §§1–7 at 04:50 UTC, including Bessel slot summation over distinct coordinate wedges, different coarse sigma-fields with same full variance, SO4 signed conjugation and Pauli twirl, rate constants. For K>2^L use direct dimension bound or cap R at 2^L; no fixed-K conclusion. All earlier limitations retained.
