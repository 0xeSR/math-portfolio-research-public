**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections 1–4 independently mathematically audited PASS. Exact Petz and sandwiched prior-weighted two-copy transfer, explicit nonnegative pair weights and dimension-only correlation bounds. A sufficient condition for mean-entropy plateau, not a proof of the condition, a complete Lean formalization, or an exponential passive lifetime claim.

# Prior-weighted swap transfer criterion for an actual mean-entropy plateau

A concrete positive two-copy transfer reduction. No proof of needed late-history correlation bound; does not resolve passive exponential phase. Uses prior-weighted relative entropy rather than raw Hilbert-Schmidt increments, so directly sufficient for mean plateau at exponential horizons without rank penalty.

## 1. Actual normalized entropy production via prior-weighted defect

At actual past fine history X let |ψ_X>_{RQ} be pure branch, σ physical, ρ reference, with same nonzero spectra and physical support projector P. For b fresh layers use product reference measure ν sampling genuine independent Haar/mask priors but uniform measured outcomes, density-weighted Kraus K_y. Write E_y=K_y†K_y, Z_y=Tr σ E_y actual outcome density, M_y=Z_y ρ'_y unnormalized conditional reference, B_y=M_y−Z_yρ. A Schmidt isometry identifies M_y=√ρ (P E_y P)^T √ρ on prior support. M_y=0 on null Z. Define
A_w(σ)=∫ Tr(B_y² ρ^{-1}) dν
       =∫ [Tr σ E_y P E_y−Z_y²] dν,
where inverse on support. Equality by cyclic trace on Schmidt support. This weighted quantity is nonnegative and removes spurious smallness of unweighted HS from high rank.

Actual entropy loss g_b(σ)=Sρ−E_Born Sρ'_y=I(R:Y)=∫ Z_y D(ρ'_y||ρ) dν. Relative entropy bits ≤Petz order-2 divergence ≤χ²/ln2, where χ²=Tr[(ρ'_y−ρ)²ρ^{-1}]=Tr(B_y²ρ^{-1})/Z_y². Prior support inclusion automatic from positive martingale.

Use previously audited uniform actual Born likelihood concentration (the main R72 manuscript, finite-dependent actual Born records and classical Rényi pressure section): for fixed sufficiently large b and any ε>0, except event bad of probability δ_L≤4 exp(−c_ε Wb) uniformly arbitrary state and earlier X (W=L/2), log Z_y≥(r(d,p)−ε)Wb, natural logarithms. Do not bound bad event relative entropy using inverse tiny eigenvalues. Instead conditional chain:
I(R:Y)=I(R:bad)+Pr(good) I(R:Y|good)+Pr(bad) I(R:Y|bad).
First ≤H₂(δ_X), last ≤δ_X log₂D (D=d^L). Good conditional MI weighted ≤∫_good Z_y D(ρ'_y||ρ)dν (exact Holevo identity adds nonnegative relative entropy of good-event mean to prior). Apply χ² on good yields rigorous bound, averaging X:
E g_b(σ_X) ≤ H₂(δ_L)+δ_L L log₂d
  +(1/ln2) e^{−(r−ε)Wb} E A_w(σ_X).
For δ_L≤1/2, use H₂ monotonicity. Thus if at all block-start actual histories times t from a known t0→∞, t0=o(L), through T_L=e^{αL}, one can establish
E_X A_w(σ_X) ≤ exp[(r−ε)Wb−γL]
with fixed b and γ>0, then summing block losses gives mean entropy-density plateau for α<min(γ,c_ε b/2), absorbing final partial block via monotonicity/next full b. The independently audited mean-plateau spectral theorem then gives full h∞ passive rates. This is a conditional criterion, not the claimed actual bound.

## 2. Exact nonnegative swap transfer

Define T_b=∫ E_y⊗E_y dν on two physical copies. Compute backwards from terminal identity by density-squared outgoing site measurement maps and Haar pair twirls. For site swap F_i, both identity or F_i under measured site averaging become M_i=d Σ_z P_z⊗P_z (uniform outcomes with factor d²), while unmeasured unchanged. Thus site map sends I→(1−p)I+p M and F_i→(1−p)F_i+p M. On two-copy d-site space, Tr I=d², Tr(F_i I)=d, Tr F_i=d, Tr(F_i²)=d², Tr M=Tr(F_i M)=d².

Pair Haar conjugation twirl in dimension q=d² sends any operator X to α I_pair+β F_pair, where
α=(Tr X−Tr(F_pair X)/q)/(q²−1),
β=(Tr(F_pair X)−Tr X/q)/(q²−1).
For product local swap bits (s,t)∈{0,1}² after site maps, let a=1+p(d−1), z=a/d=p+(1−p)/d, t_0=u_1=q, t_1=u_0=q z. Then Tr X=t_s t_t, Tr(F_pair X)=u_s u_t, ratio in [1/q,q], so both coefficients nonnegative. Explicit pair weights:
A=α_00=β_11=(q²−q z²)/(q²−1),
B=β_00=α_11=(q² z²−q)/(q²−1),
C=α_01=β_01=α_10=β_10=q z/(q+1).
At p=0, A=1,B=0,C=d/(d²+1); p>0 B>0. Thus exact positive finite classical transfer on swap-bit rows, alternating pair geometry, initial all zeros backwards from terminal identity, final pair-constant bits on first matching. In particular T_b=Σ_{S union initial pairs} c_S F_S with c_S≥0.

For F_full global swap, Tr[(σ⊗P) T_b F_full]=∫ Trσ E_y P E_y, and Tr[(σ⊗σ) T_b]=∫Z_y². Partial swap trace identity gives
A_w(σ)=Σ_S c_S D_S(σ),
D_S=Tr(σ_{S^c} P_{S^c})−Tr(σ_S²)≥0.
Here marginals of P are unnormalized. This is an exact nonnegative transfer sum, not an upper bound by global rank alone.

Proof D_S positivity and interpretation: for pure R S C (C=S^c), with ρ=ρ_R, joint X=ρ_RS in Schmidt basis, Tr(σ_C P_C)=Tr[X (ρ^{-1}⊗I) X]. To see use Schmidt vectors |v_i>_{SC}, λ_i>0; X blocks X_{ij}=√λ_iλ_j Tr_C |v_i><v_j|. Sum weighted HS norm ∑_{ij} λ_j ||Tr_C |v_i><v_j|||₂² (depending inverse orientation i/j, symmetric sum same). Bipartite matrix identity ||Tr_C |v_i><v_j|||₂²=Tr[(|v_i><v_i|)_C (|v_j><v_j|)_C], yielding physical formula. Then
D_S = Tr[(X−ρ⊗σ_S)(ρ^{-1}⊗I)(X−ρ⊗σ_S)]
    = ||(ρ^{-1/2}⊗I)(X−ρ⊗σ_S)||₂².
Cross terms equal Trσ_S², so exact weighted conditional correlation norm. It vanishes when R and S product (also S empty). Thus the c_S transfer couples to actual reference/physical correlations, not only physical entropy/marginals, consistent flat-spectrum statewise obstruction.

## 3. Statistical mechanics interpretation and remaining gap

Pair weights A,B,C can be written as triangular spin interaction w(s,t,u)=const exp[J st+K u(s+t)], now spins ±1, with exp(4K)=A/B and exp(4J)=AB/C² (p>0). K≥0 while
AB/C²=1−q(z−z^{-1})²/(q−1)²≤1,
so J≤0 (frustrated anisotropic interaction). This is ordinary annealed two-copy swap transfer, not a normalized Born posterior transfer. Its partition weights are explicitly computable for finite L,b and related to known replica spin models. Positive h∞ does not yet imply required weighted boundary-correlation expectation Σ c_S E D_S small. Even a transfer-sector surface tension estimate may be overwhelmed by bulk annealed likelihood free-energy gap ψ(2)−r if denominator simply replaced by typical pressure for long spacetime slabs; our criterion uses fixed b and demands genuine actual-history boundary estimate to avoid that. Flat-spectrum local-marginal drift obstruction shows no state-uniform bound from entropy density.

Potential use: exploit actual typical posterior reference correlations D_S under a transfer-weighted distribution of S, rather than all operator supports or statewise spectrum. Need uniform through late finite-ring times, after winding, and quantitative control of rare histories. No current proof. No claim new prior-art two-copy Ising representation.


## 4. Sharper sandwiched weighted transfer (independently derived and audited)

Use monotonicity of sandwiched Rényi divergence in order to bound Umegaki D(ρ'||ρ)≤log₂ Tr[(ρ^(-1/4)ρ'ρ^(-1/4))²]≤(1/ln2) Tr[(ρ^(-1/4)(ρ'−ρ)ρ^(-1/4))²], since linear cross term vanishes and prior sandwiched square trace1. Inverses on support. Define
A_s(σ)=∫ Tr[(ρ^(-1/4) B_y ρ^(-1/4))²] dν
       =∫ [Tr(√σ E_y √σ E_y)−Z_y²] dν.
Schmidt formula and cyclic trace give equality. This is ≤Petz A_w by (λ_i λ_j)^(-1/2)≤[(λ_i)^(-1)+(λ_j)^(-1)]/2 and Hermitian paired entries of B. Same good/bad likelihood chain in §1 gives stronger entropy-loss criterion with A_s replacing A_w. It is continuous in σ, unlike support-projector expression, including rank changes.

The same transfer T_b exactly gives
A_s=Σ_S c_S D_s(σ),
D_s=Tr[(Tr_S √σ)²]−Trσ_S²
   =Tr[Δ (ρ^(-1/2)⊗I_S) Δ (ρ^(-1/2)⊗I_S)]
   =|| (ρ^(-1/4)⊗I_S) Δ (ρ^(-1/4)⊗I_S)||₂²≥0,
where Δ=ρ_RS−ρ⊗σ_S in any pure purification, S^c complement. For proof use Schmidt blocks X_ij=√(λ_i λ_j) Tr_{S^c}|v_i><v_j|; squared weighted norms give coefficients √(λ_i λ_j) times complement overlap, exactly purity of Tr_S√σ; prior term HS²=Trσ_S², cross terms equal same. All expressions independent of reference basis.

A useful dimension-only bound (independently derived in companion proof):
D_s≤d^{|S|} ||Δ||₁ ≤ d^{|S|} sqrt(2 ln2 I(R:S)).
Indeed positive block inequality ρ_RS≤d^{|S|} ρ⊗I_S implies inverse-sandwiched ρ_RS lies between zero and d^{|S|}I on support. Subtract I⊗σ_S gives operator norm≤d^{|S|}; pair this operator with Δ in trace and apply quantum Pinsker. No dependence on prior smallest eigenvalue. Continuity also follows directly from Powers–Størmer ||√σ−√τ||₂²≤||σ−τ||₁ and partial trace HS bound ||Tr_S X||₂≤d^{|S|/2}||X||₂, so difference in first squared norm ≤2d^{|S|}√||σ−τ||₁.

D_s is concave as a functional of physical σ: using matrix units E_ij=|i><j| on S,
Tr[(Tr_S√σ)²]=Σ_{ij} Tr[(E_ij⊗I)√σ(E_ji⊗I)√σ],
each term concave by standard Lieb trace concavity at exponent 1/2; subtract convex Trσ_S². Thus A_s nonnegative concave and its mean decreases under refining earlier records (recent-window conditional mean and Jensen). This upper alone cannot establish late exponential-small average: audited actual pre-winding entropy drift has subexponential lower bound at every diverging sublinear time, while likelihood bad event is exp-small for fixed sufficiently large b, so A_s cannot already have the required exp-small pressure-normalized average there. Need genuinely late typical-history or winding stability mechanism.

At b=1, weights factor across pair blocks, and when using the dimension-only bound d^{|S|}, total weight per pair A+Bq=q z²=(1+p(d−1))². Normalized swap-pair probability Bq/(A+Bq); e.g. d=2 small p gives order 2p rather than tiny isolated region. Thus controlling only fixed local R:S correlations does not control transfer-weighted typical support of extensive size; actual high-dimensional reference decoupling needed.

Standard analytic tools used: Araki–Lieb–Thirring/sandwiched Rényi order monotonicity, Lieb trace concavity, quantum Pinsker and Powers–Størmer. Petz version and sandwiched improvements independently mathematically audited. No novel prior claim on standard two-copy permutation representation or these inequalities; specific pressure-weighted actual boundary criterion is the application. Still missing late-time actual bound, no plateau proof.


## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

