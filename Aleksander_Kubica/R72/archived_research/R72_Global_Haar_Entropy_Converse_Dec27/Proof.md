# General entropy-budget converse to complete forgetting under globally scrambled local quantum noise
Private R72 continuation, 27 December 2026. This gives a uniform lower against every replacer, not just the realized output baseline, for arbitrary finite-dimensional local CPTP noise under a fixed number of independent global Haar macro-layers. It is a converse only; does not claim matching achievability for all channels. No constant local elementary gate-depth or historical priority claim.

## Statement
Let N:M_d→M_d be fixed CPTP, d≥2, σ=N(I/d), normalized Choi J_N, H_B=S(σ), H_E=S(J_N). Consider on n qudits t layers (t fixed positive integer) each N^⊗n after independent global Haar U_j (first U_1 arbitrary is enough). Let Φ_t realized channel, and g_n=min_{ω density} ½||Φ_t−R_ω||diamond. If

    Γ_t := H_E + (t−1) min(H_E,2H_B) < ln d+H_B,

then g_n→1 in probability over the Haar gates, hence also distance to the actual restart-output comparator tends1. For unitary N this is trivial and consistent with Γ_t=0. A pure-output replacer (H_B=0) has H_E=ln d so strict inequality not satisfied. For unital N, H_B=ln d and H_E≤2ln d, so condition reduces to t H_E<2ln d, the Pauli entropy lower in global Clifford theorem. No general converse at equality and no matching upper beyond independently proved cases.

## 1. Mixed-input Haar typicality lemma
For any fixed finite-dimensional CPTP M:M_d→M_b with μ=M(I/d), normalized Choi J_M, and fixed local input state ρ, assume

    S(ρ)+S(J_M)>S(μ).

Then for global Haar U on D=d^n, M^⊗n(U ρ^⊗n U†) converges to μ^⊗n in trace norm in expectation exponentially fast and hence with exponentially high probability (choose a smaller exponential rate via Markov). It also holds if the mixed input differs from ρ^⊗n by a trace norm tending to zero on a preceding good event, adding that discrepancy by CPTP contraction. Here Haar mean always μ^⊗n independent of spectrum; the claim is concentration/trace norm, not mere mean.

Proof: choose small δ>0 with strict entropy gap >3δ. Spectrally truncate ρ^⊗n to its typical eigenvalues exp[−n(Sρ±δ)], keeping a positive subnormalized state ρ_typ with trace u≤1, lost mass β_ρ exponentially small and ||ρ_typ||∞≤e^{−n(Sρ−δ)}. Similarly truncate J_M^⊗n to eigenvalues exp[−n(S(J_M)±δ)], defining CP trace-nonincreasing T≤_cp M^⊗n, lost Choi mass β_J exponentially small and ||T||_F²=D²Tr(J_typ²)≤D² e^{−n(SJ_M−δ)}. These use finite spectra on their positive support; if a state has zero eigenvalues they contribute no probability. Replace original output by T(Ad_U ρ_typ) and comparator by u T(I/D), paying total expected trace error at most 2β_ρ+2β_J: input truncation positive loss trace β_ρ under TP, CP missing output mass expectation u β_J by Haar first moment, comparator loss ≤β_ρ+β_J. Let X=ρ_typ−u I/D, traceless Hermitian with ||X||²_2≤Tr ρ_typ²≤e^{−n(Sρ−δ)}. Haar adjoint covariance on traceless Hermitians gives

    E||T(Ad_U X)||²_2 ≤ ||T||_F²/(D²−1)·||X||²_2
                       ≤2 e^{−n(SJ_M+Sρ−2δ)}.

Take output typical projection P_μ of rank≤exp[n(Sμ+δ)], tail β_μ on μ^⊗n exponentially small. Since T≤_cp M_n and average input u I/D, expected tail masses of T(Ad_U ρ_typ) and comparator u T(I/D)≤β_μ. Gentle projection and Jensen cost at most 4√β_μ unhalved trace norm; inside projection, rank-HS bound gives expected trace norm≤√2 exp[−n(SJ_M+Sρ−Sμ−3δ)/2]. All terms exponential. This is fixed mixed-state decoupling with ordinary Haar second moment and typical Choi smoothing; no novel generic decoupling theorem asserted.

## 2. Actual output baseline stabilizes for every fixed # layers
Assume N not unitary. Since input/output dimensions equal, S(J_N)>0: Choi rank1 would imply a single Kraus isometry, hence unitary. Let σ_j=Φ_j(I/D) be actual baseline after j layers. At j=1 exactly σ_1=σ^⊗n independently of U_1. Applying lemma with M=N, ρ=σ, entropy condition Sσ+S(J_N)>Sσ holds strictly. Thus for each U_j independent Haar, N^⊗n(U_j σ^⊗n U_j†) is close to σ^⊗n with exponentially high probability. By CPTP contraction,

    ||σ_j−σ^⊗n||_1 ≤ ||σ_{j−1}−σ^⊗n||_1
                     + ||N^⊗n(U_j σ^⊗n U_j†)−σ^⊗n||_1.

For t fixed, union and iteration give all actual baselines close exponentially on a high-probability event. The same states are system marginals arising from normalized Bell input to full circuit, since reference ignored. No claim that full channel has already forgotten—just baseline stabilization.

## 3. Bound each environment's high-probability support
Take a fixed Stinespring isometry W:N input→B⊗E, ζ=N^c(I/d)=environment state for tracial input, and use fresh E^n each layer. The pure Choi Stinespring vector implies Sζ=H_E and S(J_{N^c})=H_B. Start with normalized Bell vector on full n-site input and reference R (dim D), then actual gates and Stinespring isometries produce a pure overall state on final B, R and environments E_1,...,E_t (each denotes n local environments). First environment marginal exactly ζ^⊗n since initial system marginal is τ. Thus its typical projection has rank≤exp[n(H_E+δ)] and missing mass exponentially small.

For j≥2, there are two support mechanisms:

**If H_E<2H_B**: Apply the mixed-input Haar lemma to M=N^c and ρ=σ, using Sρ+S(J_{N^c})=2H_B>H_E=Sζ. Thus N^{c⊗n}(U_j σ^⊗n U_j†)≈ζ^⊗n. Actual input baseline σ_{j−1} differs little by section2; CPTP complement contraction adds only that trace discrepancy. New environment marginal for the actual Bell trajectory is therefore close to ζ^⊗n, irrespective of correlations with older environments/reference. Its ζ typical projection has rank≤exp[n(H_E+δ)] and vanishing missing mass.

**If H_E≥2H_B**: A different geometric support argument suffices, even if complement output cannot be shown close to ζ^⊗n. Let P_σ be ordinary typical projection of σ^⊗n with rank R_σ≤exp[n(H_B+δ)], tail β_σ exponentially small. System before current U_j has actual marginal σ_{j−1}; after U_j its high-mass subspace V=U_j ran P_σ has same rank and missing mass o(1) by section2. The current output B after W^⊗n also has marginal σ_j close to σ^⊗n, so projection onto output P_σ has missing mass o(1). Consider the image subspace (P_σ⊗I_{E_j}) W^⊗n(V). Choose spanning input basis of V and output basis of P_σ; collecting their coefficient vectors in E_j defines a subspace T_j⊂E_j of dimension≤dim V·rank P_σ≤exp[2n(H_B+δ)]. The whole projected image lies in ran P_σ⊗T_j by construction. Starting from actual pre-layer pure global trajectory (system may be entangled with R and previous environments), project onto V on system; gentle measurement costs o(1) trace norm on entire joint state. Apply W (isometry preserves norm), project output onto P_σ; its missing mass is at most actual output tail plus previous gentle trace error, hence o(1), and gentle costs o(1) again. Resulting subnormalized joint state has E_j support contained in T_j and differs from the original post-layer joint state by o(1) trace norm. Therefore environment marginal has Tr[(I−P_Tj)ζ_actual,j]=o(1). Later gates act only on new system and later environments, so this old environment marginal remains unchanged. T_j may depend on realized gates, which is permitted for a lower-bound measurement/support argument. This establishes effective support rate 2H_B without assuming independence or complement typicality.

Combining, after fixing sufficiently small entropy windows δ, every environment j has a high-mass subspace of rank≤exp[n(h_j+2δ)] with h_1=H_E, h_j=min(H_E,2H_B) for later ones. Projections are on distinct environments, so commute; the operator inequality I−⊗P_j≤Σ(I−P_j) implies the joint environment has mass1−o(1) in the tensor product support, even though all environments may be correlated. Its total rank≤exp[n(Γ_t+2tδ)]. Project the overall pure final state onto this tensor product support and normalize; tracing environments gives a state ṼJ_t on B⊗R of rank≤exp[n(Γ_t+2tδ)], close to actual normalized Choi J_t in half trace distance o(1) by pure-state overlap/gentle measurement. Thus sum of largest this many eigenvalues of J_t is1−o(1) by testing support of ṼJ_t and Ky Fan variational maximum.

## 4. Strengthen rank lower to uniform min-replacer test
Fix δ>0 small enough that Γ_t+(2t+3)δ<ln d+H_B (strict assumed). If H_B=0, σ pure implies N pure replacer (output support fixed rank1) hence HE=ln d and strict condition impossible, so take H_B>0 and additionally δ<H_B/2. Put a=e^{−n(Γ_t+(2t+1)δ)}. Let Q be spectral projector of actual J_t onto eigenvalues≥a. The previous rank-compression result implies Tr(Q J_t)≥1−o(1): among the largest exp[n(Γ_t+2tδ)] eigenvalues, those <a total≤e^{-nδ}; remaining tail o(1). Also J_t≥a Q in PSD order, so taking reference partial trace gives σ_t≥a Tr_R Q. This latter inequality is essential for controlling **all** comparators, not merely product baseline overlap.

Let P be output spectral projector of σ_t onto eigenvalues≤b=e^{−n(H_B−2δ)}. Its σ_t mass tends1. Indeed excluded P_hi has rank≤b^{-1}=exp[n(H_B−2δ)] by trace1. For product σ^⊗n, on usual typical support eigenvalues≤exp[−n(H_B−δ)], and tail βσ→0; hence Tr(P_hi σ^⊗n)≤exp[−nδ]+βσ. Trace norm closeness of actual σ_t from section2 shows Tr(P_hi σ_t)→0. Thus Pσ_tP≤b I and P has actual high marginal mass.

Consider effect T=(P⊗I_R) Q (P⊗I_R), 0≤T≤I. Under actual Choi J_t, it has acceptance1−o(1): Q mass high; inserting P costs o(1) by gentle projection on actual Choi using its marginal tail. For an arbitrary comparator state ω on output B, Choi of its replacer is ω⊗I_R/D (order B,R). Then

    Tr[T(ω⊗I/D)] = D^{-1} Tr[ω P (Tr_R Q) P]
                  ≤ (D a)^(-1) Tr[ω Pσ_tP]
                  ≤ b/(D a)
                  = exp[n(Γ_t+(2t+3)δ−ln d−H_B)] →0.

This single effect depends only on actual circuit (not ω) and discriminates from *every* comparator uniformly. Half trace distance lower≥difference of acceptances→1. Bell probe is admissible in complete diamond, so g_n→1 in probability. This proves theorem. It handles fixed t, not arbitrary increasing depth without additional uniform bounds, and gives no conclusion when entropy inequality fails or is equality.

For unitary N, t-layer unitary channel always has pure normalized Choi; directly Bell rank-one test has probability ≤1/D²? For maximally entangled output-reference and comparator ω⊗I/D, overlap=1/D² for any ω, so min-replacer half distance≥1−1/D²→1. This handles HE=0 case omitted from baseline-mixed lemma.

## Primary prior-credit hold and limitations
The fixed-probe mixed-input Haar lemma is a direct typical-subspace/one-shot-decoupling specialization; Dupuis et al. arXiv:1012.6044 and canonical typicality literature credited. Entropy-volume and low-rank Bell lower for noisy global Pauli circuits relate to standard intrinsic randomness and random-channel Choi-rank arguments; see global Clifford note and random-channel sources arXiv:2612.22373, 1612.00401. The candidate distinct aspect here is the general nonunital global-layer budget Γ_t with baseline stabilization, complement-or-geometric environment support compression, and the uniform-any-comparator test from high-eigenvalue Choi projector dominated by actual marginal. Historical novelty not established. This is not the sharp converse for all noise (environment correlations could reduce rank further), and not claimed to match the entanglement-cost two-layer sufficient criterion generally. Full global Haar macrosteps, fixed t, no local elementary-depth conclusion, no arbitrary deterministic nonunital gate theorem. No Lean verification/publication or rating claim.
