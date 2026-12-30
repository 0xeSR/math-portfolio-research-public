**Author: Sai Suhas Rangineeni.** Independent mathematical audit passed. No end-to-end Lean verification, external historical priority confirmation, or passive exponential lifetime proof claimed.

# Native monitored-Haar entropy drift versus shallow reference and shared quantum resource
Supporting strengthening of independently audited conditional Choi-state preparation-radius theorem. 24 December 2026. Exact actual Born next-layer entropy loss, not passive lifetime. Entropies and relative entropies in bits except explicit exponential testing exponents in natural logs.

Let pure ψ_RQ have S(R)≥hL, h>0. Suppose ρ on RQ is obtainable from arbitrary local circuit radius r with input resource ω, independent extra local ancillas allowed. The resource can be pre-shared entangled (or correlated classical). Compare with same circuit on σ_in a product resource (or an s-shallow preparable state), producing σ. Set T=D₂(ρ||σ)≤D₂(ω||σ_in) by data processing (same circuit and same independent ancillas). For product marginals σ_in=⊗ω_i, RHS initial multipartite total correlation. If comparison prep radius s, replace r by r+s below. More generally the bounds only require a comparison state σ with separated spatial-block independence at radius r, and T a bound on D₂(ρ||σ).
 
Let e=Tdist(ψ,ρ) (half trace norm). For fixed h,d,p, e sufficiently small constant, there exist A,B>0 such that, for r fixed and L sufficiently large depending r (or r≤small c log L uniformly),
actual next-layer entropy loss of ψ + C T ≥ A exp(−B(r+1)) L
with universal C (e.g. 5 after constants adjustment). In particular low actual Born drift and high S(R) force either growing r or extensive pre-shared resource relative entropy for every fixed r, even at fixed trace approximation error. No claim about arbitrary shared quantum resources with large cost. For exact preparation ρ=ψ, a stronger direct relative entropy bound avoids L e^-O(r) large-sample condition, valid with b=O(r+1) sufficiently smaller than L.

## 1. Aggregate area bound from relative entropy to localized comparison
Choose aligned even blocks B of b≈C_h,d(r+1), as original proof (increase fixed constant as needed), interior A_B removing 2r+1 spatial sites at each end. A_B includes both R,Q. Leave remainder <b. Let A_all union interiors, W complement (gaps and remainder), |W|≤(4r+2)L/b+b. σ_Aall product across interiors due disjoint cones. Thus D₂(ρ_Aall||σ_Aall)≥TC(ρ_Aall)=Σ S(ρ_A_B)−S(ρ_Aall), by exact relative entropy to product decomposition (if infinite divergence bound trivial). It is ≤T by contraction. Fannes–Audenaert on each interior and on union yields
TC(ψ_Aall)≤TC(ρ_Aall)+4e L log₂d+(#blocks+1)h₂(e),
since combined spatial local dim d². Purity ψ gives S(ψ_Aall)=S(ψ_W)≤2 |W| log₂d, and subadditivity S(ψ_RBQ_B)≤S(ψ_A_B)+2|B\A_B|log₂d. Sum:
Σ_full B S(ψ_RBQ_B)≤T+4 |W|log₂d+4eL log₂d+(#blocks+1)h₂(e).
Choose b large constant times (r+1)logd/h, e small h/(constant logd), and L≫b logd/h; all terms except T ≤hL/4 (e.g. b≥512(r+1)logd/h, e≤h/(128 logd), increase L to handle remainder). If T≥hL/4 the target lower already true by making A≤h/4; otherwise sum block MI in ψ ≥2hL−T−hL/4−2b logd ≥1.25hL for L large. Fannes block MI difference to ρ costs ≤4e b logd+3h₂(e), so Σ I(R_B:Q_B)_ρ≥hL. In exact case e=0 and same area with no continuity costs.

Select m≥hL/(16b logd) high blocks of one parity, separated>2r, each I(R_B:Q_B)_ρ≥h b/2, as in audited proof. Trace correlation ≥h/(8 logd) by conditional entropy continuity. Measure each R_B by Haar complete basis and Q_B by actual next layer independent pair Haar/masks, retaining record. Haar IC inverse as before implies local classical TV correlation of each ρ block ≥κ_b=p^b h/[8 logd (2d^b−1)(2d²−1)^(b/2)]. Selected combined R/Q marginal under σ independent, so after measurements its output law Q0 is product across selected pair records.

## 2. Exact preparation simpler bound
If ρ=ψ, let P actual classical joint measured law of selected (X_B,Y_B). D(P||Q0)≤T, hence TC(P_pairs)=D(P||⊗_B P_B)≤T. For classical pair variables with local MI finite, entropy/relative entropy chain identity
I_P(X:Y)=Σ_B I_P(X_B:Y_B)+TC(P_pairs)−TC(P_X)−TC(P_Y)
holds by RN chain or finite partitions. Each marginal total correlation ≤TC(P_pairs) by data processing, so I_P(X:Y)≥Σ I_i−TC(P_pairs)≥m·2κ_b²/ln2−T by Pinsker. Actual entropy loss of pure ψ under full next layer ≥I_P(X:Y). Thus loss+T≥c_{h,d} κ_b² L/b≥A exp(−B(r+1))L. No Hoeffding large-sample condition; only need b and leftover/count constants valid (b≤sufficiently small hL/logd fraction). Finite r up to small linear L allowed but lower exponentially small. No claim that h∞ implies linear prep lower in robust metric.

## 3. Robust trace approximation
Let P0 be joint measured law of ρ, P that of actual ψ, so TV(P,P0)≤e. Let Q=⊗_B (P0)_B be product of P0 pair marginals, not necessarily Q0. Then
D₂(P0||Q)=TC(P0_pairs)≤D₂(P0||Q0)≤T.
Each local P0 block law has classical TV correlation ≥κ_b. Therefore same product score/Hahn events give event E under Q with Q(E^c)≤e^-a and (Q_X⊗Q_Y)(E)≤e^-a, a=mκ_b²/2. (Here e^-a uses Euler exponential, not trace error e.) P0(E^c)≤(T ln2+ln2)/a by binary relative entropy. Trim E to E' as in audited proof, on marginal likelihood ratios dP_X^ac/dQ_X and dP_Y^ac/dQ_Y at most exp(a/4), excluding Q-null carriers of singular parts. These removed events have Q marginal probability ≤exp(−a/4), and data processing D(P0_X||Q_X),D(P0_Y||Q_Y)≤T ln2 in nats bounds each corresponding P0 probability by 4(T ln2+ln2)/a (if Q-null, P0 mass zero when divergence finite). Thus
P(E')≥P0(E')−e ≥1−e−9(T ln2+ln2)/a,
(P_X⊗P_Y)(E')≤e^{a/2}(Q_X⊗Q_Y)(E)≤e^-a/2.
Binary testing in nats gives
I_P(X:Y) ln2 ≥ P(E') a/2−ln2 ≥ (1−e)a/2−(9/2)T ln2−(11/2)ln2.
Hence actual next entropy loss + (9/2)T ≥(1−e)a/(2 ln2)−11/2. For a sufficiently large (r fixed, L large; or r≤small c log L), RHS ≥a/(4 ln2) after conservatively increasing threshold since e≤1/12. Thus loss+5T≥A exp(−B(r+1))L again, combining case large T. Constants depend h,d,p only, finite-size thresholds as original robust proof. No assertion uniform r~L under fixed trace approximation.

## 4. Native trajectory implication
Apply pointwise to high-entropy normalized actual Born ψ_y at time t. If h∞>0 and h<h∞, for each fixed t then L→∞ entropy high with probability→1 by audited finite-depth concentration. Average drift δ_t→0 as t→∞. For any fixed r and fixed allowed trace error, if a resource ω_y and radius-r local circuit approximate ψ_y then their total correlation (or relative entropy distance to s-shallow reference) must be extensive on typical low-drift trajectories: from bound loss_y/L+5T_y/L≥A exp(−B(r+1)), Markov on nonnegative loss_y/L shows probability[high entropy, approximation with T_y/L below A exp(−B(r+1))/10]≤2 δ_{L,t} exp(B(r+1))/A. Circuit/resource may depend arbitrarily on complete classical target record y. No need measurable choice; inclusion in measurable loss threshold event gives outer probability bound. This quantifies pre-shared resource alternative to increasing causal radius, not an entropy plateau or passive storage result.

All measurement operations as previous audited proof, no postselection in approximating CPTP preparation. Arbitrary common classical seed also excluded with smaller error for pure target by convex mixture component selection, independently of TC. Here relative entropy bound is additionally meaningful for pre-shared quantum states. Independent mathematical audit passed.


**Related work.** Suzuki, Haferkamp, Eisert and Faist, *Quantum complexity phase transitions in monitored random circuits*, arXiv:2305.15475, Quantum 9, 1627 (2025), Theorem 5, treats exact gate-count complexity at the percolation threshold, rather than the robust local causal-radius, mixed posterior and shared-resource questions here. No first general monitored complexity transition claim.

**AI disclosure.** AI was used in developing, drafting, checking and revising the mathematical arguments. Formal verification and external specialist evaluation remain separate.

