import scripts.DefectActualTraceMovedCap
import scripts.DefectActualTraceLipschitz
/-! Both endpoint graphs of every actually moved proposal obey the
same source event. On all other proposals the ratio test is precisely
zero, so the reversible side has no exceptional set loss. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualMesoscopicCompression Vu.DefectActualRestrictedTraceTest Vu.DefectActualOrdinaryRejection
 Vu.DefectActualTraceMovedCap Vu.DefectActualBicyclicFlux Vu.DefectActualDeletedPairComparison
 Vu.DefectMesoscopicInversionTest Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceRootCoercivity
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
namespace Vu.DefectActualTraceStationary
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def F (P:Graph N d→Prop) (η:ℝ) (G:Graph N d):ℂ:=if P G then star (test (D N d η (signal G η))) else 0
theorem weighted_law [Nonempty (Graph N d)] (f:Graph N d→ℂ) (k:Proposal N d→ℂ):
    (𝔼 s:Proposal N d,(f (graphOf s)*k s))=(𝔼 G:Graph N d,(f G*(𝔼 s:Pair G,k (mk G s)))):=by
  rw [proposal_expect];apply Finset.expect_congr rfl;intro G _
  rw [prod_mean];change (𝔼 e:OrientedEdge G,𝔼 e':OrientedEdge G,(f G*k (mk G (e,e'))))=_
  simp only [←Finset.mul_expect]
theorem one_over (hN:0<N):1/(N:ℝ)≤1:=(div_le_one (by positivity)).mpr (by exact_mod_cast (show 1≤N by omega))
theorem pointwise (s:Proposal N d) (R r:ℕ) (P:Graph N d→Prop) (η B E:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (hηd:η≤d)
    (hB:0≤B) (hE:0≤E) (hG:∀G,good R G ∧ P G→‖signal G η‖≤B)
    (hK:‖K (admiss R r P) η s‖≤336*E):
    let q:=admiss R r P;let Ω:=fun G=>good R G ∧ P G;let τ:=switchEquiv N d q
    ‖(F Ω η (graphOf s)-F Ω η (graphOf (τ s)))*K q η s‖≤(8*(28+16*B)*336*E)/((N:ℝ)*η):=by
  intro q Ω τ
  by_cases hh:guard q s
  · have hs:τ s=rawFlip s:=by change restrictedFlip rawFlip q s=_;rw [restrictedFlip,if_pos hh.2]
    have ho:Ω (graphOf s):=⟨hh.2.1.1,hh.2.1.2.1⟩
    have hn:Ω (graphOf (τ s)):=by rw [hs];exact ⟨hh.2.2.1,hh.2.2.2.1⟩
    have hR:‖Vu.DefectActualWeightedCross.R0 (N:=N) (d:=d) η‖≤1:=(Vu.DefectActualTraceLipschitz.Rcap N d η hN hd).trans (one_over hN)
    have h₁:=Vu.DefectActualTraceLipschitz.actual N d η B _ _ hd hη hηd hR (hG _ ho) (hG _ hn)
    have h₂:=lipschitz (D N d η (signal (graphOf s) η)) (D N d η (signal (graphOf (τ s)) η))
    have h₃:=Vu.DefectActualTraceRankShift.actual s q η hη
    have h₀:‖F Ω η (graphOf s)-F Ω η (graphOf (τ s))‖≤2*((28+16*B)*(4/((N:ℝ)*η))):=by
      simp only [F,if_pos ho,if_pos hn,←star_sub,norm_star]
      exact h₂.trans (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by norm_num))
    rw [norm_mul];exact (mul_le_mul h₀ hK (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [rejected s q η hη hh,mul_zero,norm_zero];positivity
theorem actual [Nonempty (Graph N d)] (R r l:ℕ) (a C η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (hηd:η≤d)
    (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let Ω:=fun G=>good R G ∧ P G;let q:=admiss R r P
    let e:=error a C d N l (param d η)/factor d;let E:=err d r η (error a C d N l (param d η))
    0≤e→0≤E→E≤1→
    ‖𝔼 G:Graph N d,(F Ω η G*(𝔼 s:Pair G,K q η (mk G s)))‖≤4*(28+16*(1+e))*336*E/((N:ℝ)*η):=by
  intro P Ω q e E he hE hE1
  haveI:Nonempty (Proposal N d):=Fintype.card_pos_iff.mp (by rw [proposal_card];exact Nat.mul_pos Fintype.card_pos (pow_pos (Nat.mul_pos hN (by omega)) _))
  let τ:=switchEquiv N d q
  let f:=fun s:Proposal N d=>F Ω η (graphOf s)
  have hG(G:Graph N d)(hp:Ω G):‖signal G η‖≤1+e:=by
    have h₁:=literal_source G η a C l hd hη hp.2
    have hh:=norm_add_le (signal G η-center d η) (center d η);rw [sub_add_cancel] at hh;linarith only [hh,h₁,center_norm d η hd hη]
  have hstep(s:Proposal N d):‖(f s-f (τ s))*K q η s‖≤8*(28+16*(1+e))*336*E/((N:ℝ)*η):=
    pointwise s R r P η (1+e) E hN (by omega) hη hηd (by positivity) hE hG (literal s hd η a C hη r l R hr hR hE hE1)
  have hbound:‖𝔼 s:Proposal N d,((f s-f (τ s))*K q η s)‖≤8*(28+16*(1+e))*336*E/((N:ℝ)*η):=by
    apply (RCLike.norm_expect_le (K:=ℝ)).trans
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hstep s)
  have hw:=physical_stationary q η hη f
  change 2*(𝔼 s:Proposal N d,(f s*K q η s))=(𝔼 s:Proposal N d,((f s-f (τ s))*K q η s)) at hw
  rw [←hw,norm_mul,Complex.norm_ofNat] at hbound
  rw [←weighted_law]
  change ‖𝔼 s:Proposal N d,(f s*K q η s)‖≤_
  have hb:2*‖𝔼 s:Proposal N d,(f s*K q η s)‖≤2*(4*(28+16*(1+e))*336*E/((N:ℝ)*η)):=hbound.trans_eq (by ring)
  exact (mul_le_mul_left (by norm_num : 0<(2:ℝ))).mp hb
#print axioms weighted_law
#print axioms pointwise
#print axioms actual
end Vu.DefectActualTraceStationary
