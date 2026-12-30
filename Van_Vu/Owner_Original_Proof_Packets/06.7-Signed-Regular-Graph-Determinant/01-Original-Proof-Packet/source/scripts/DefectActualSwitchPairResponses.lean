import scripts.DefectActualPairIntrinsicJet
import scripts.DefectActualDeletedPhysicalResponse
import scripts.DefectActualAlternatePhaseBridge
/-! Simultaneous physical first-order control of the actual centered
determinant increment and old-edge numerator against one common
deleted block, including the small factor needed for mixed products. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualCappedEdgeMoment Vu.DefectActualWeightedCross Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualPairedEntryCap Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualAlternateLinearMean
 Vu.DefectActualAlternateCoordinates Vu.DefectActualAlternateRational Vu.DefectAlternateNumeratorJet
 Vu.DefectActualAlternateAcceptedRemainder Vu.DefectActualAlternatePhaseBridge Vu.DefectActualCompressedCoordinates
 Vu.DefectActualPhysicalLinearCoordinates Vu.DefectActualMeanBondPolynomial
namespace Vu.DefectActualSwitchPairResponses
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem old_expand (s:Proposal N d) (η:ℝ) (m p:ℂ) (hp:p-p^2+m*m=0):
  let x:=dev s η m p
  oldQ η s=l m p (x 0) (x 1) (x 2)+q2 (x 0) (x 1) (x 2):=by
  intro x
  have ha:=expand (graphOf s) η m p hp (firstEdge s)
  change cavityNumerator (graphOf s) η (firstEdge s)=_
  rw [ha]
  change _=m*((u (graphOf s) η (firstEdge s)-m)+(v (graphOf s) η (firstEdge s)-m))+(1-2*p)*(Vu.DefectActualConditionalSwitchDrift.p (graphOf s) η (firstEdge s)-p)+((u (graphOf s) η (firstEdge s)-m)*(v (graphOf s) η (firstEdge s)-m)-(Vu.DefectActualConditionalSwitchDrift.p (graphOf s) η (firstEdge s)-p)^2)
  unfold quad;ring
set_option maxHeartbeats 1000000 in
theorem actual:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(s:Proposal N d)(η a₀ C:ℝ)(r l R:ℕ)(hd:3≤d)(hη:0<η),
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a₀ l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a₀ C d N l (param d η));let q:=admiss R r P;let h:=g d η;let m:=center d η;let p:=p₀ d η;let x:=dev s η m p
  let Δ:=Real.log ‖graphRatio (switchEquiv N d q) graphOf η s‖
  let O:=(oldQ η s).re;let D:=cut s η;let k:=(1-h^2)⁻¹
  let V:=((2*k)*mix D).re;let B:=(k*D Vu.DefectActualPhysicalLinearCoordinates.a Vu.DefectActualPhysicalLinearCoordinates.b).re
  r≤l → 4*l+1≤R → 0≤E → 168*E≤1/2 → guard q s →
  |Δ|≤K*‖x‖ ∧ |O|≤K*‖x‖ ∧ |Δ-V|≤K*E*‖x‖ ∧ |O-B|≤K*E*‖x‖:=by
  obtain ⟨K,hK,hh⟩:=Vu.DefectActualPairIntrinsicJet.joint
  let K':=K+4227072;refine ⟨K',by unfold K';positivity,?_⟩
  intro N d s η a₀ C r l R hd hη P E q h m p x Δ O D k V B hr hR hE hs hg
  have h1:E≤1:=by linarith only [hs]
  have hx:‖x‖≤E:=cap s hd η a₀ C hη r l R hr hR hE hg
  have hm:=center_norm d η hd hη;have htree:=cavity_norm d η hd hη
  have hp:‖p‖≤1:=by unfold p p₀;rw [norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm htree (norm_nonneg _) zero_le_one
  have hz:=center_zero m h (center_law d η hd hη)
  have hq:Vu.DefectActualAlternateNumerator.q m m p=0:=by change (1-(-m*h))*(-m*h)+m*m=0;linear_combination hz
  have ho:=old_expand s η m p hz
  have he:graphRatio (switchEquiv N d q) graphOf η s=den m p 1 x:=by
    rw [graphRatio_accepted_compression _ _ _ hη hg.1 hg.2,actual_switch_det_polynomial]
    dsimp only [x];rw [Vu.DefectActualAlternateRational.entries,(evaluated (Vu.DefectActualAlternateCoordinates.coords s η) m p).2];rfl
  have hc:=Vu.DefectActualChartLogCap.ratio_cap s hd η a₀ C hη r l R hr hR hE h1
  change ‖graphRatio (switchEquiv N d q) graphOf η s-1‖≤168*E at hc
  obtain ⟨hz₁,hz₂,hz₃,hz₄⟩:=hh m p x hq hm hp (hx.trans h1) (by rw [←he];exact hc.trans hs)
  rw [←he] at hz₁ hz₂
  change oldQ η s=Vu.DefectAlternateNumeratorJet.l m p (x 0) (x 1) (x 2)+q2 (x 0) (x 1) (x 2) at ho
  rw [←ho] at hz₃ hz₄
  obtain ⟨hr₁,hr₂⟩:=Vu.DefectActualDeletedPhysicalResponse.actual s hd η a₀ C hη r l R hr hR hE hs hg
  have h₁:|Δ-(d1 m p x).re|≤K*‖x‖^2:=hz₂
  have h₂:|(d1 m p x).re-V|≤4227072*E*‖x‖:=(Complex.abs_re_le_norm _).trans hr₁
  have h₃:|O-(Vu.DefectAlternateNumeratorJet.l m p (x 0) (x 1) (x 2)).re|≤K*‖x‖^2:=(Complex.abs_re_le_norm _).trans hz₄
  have h₄:|(Vu.DefectAlternateNumeratorJet.l m p (x 0) (x 1) (x 2)).re-B|≤528384*E*‖x‖:=(Complex.abs_re_le_norm _).trans hr₂
  have hcap:K*‖x‖^2≤K*E*‖x‖:=by rw [pow_two,mul_assoc K E];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hK
  have hK':K≤K':=by unfold K';linarith
  refine ⟨hz₁.trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)),((Complex.abs_re_le_norm _).trans hz₃).trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)),?_,?_⟩
  · have ht:=abs_add_le (Δ-(d1 m p x).re) ((d1 m p x).re-V);rw [sub_add_sub_cancel] at ht
    unfold K';nlinarith only [ht,h₁,h₂,hcap]
  · have ht:=abs_add_le (O-(Vu.DefectAlternateNumeratorJet.l m p (x 0) (x 1) (x 2)).re) ((Vu.DefectAlternateNumeratorJet.l m p (x 0) (x 1) (x 2)).re-B);rw [sub_add_sub_cancel] at ht
    unfold K';nlinarith only [ht,h₃,h₄,hcap,mul_nonneg hE (norm_nonneg x)]
#print axioms old_expand
#print axioms actual
end Vu.DefectActualSwitchPairResponses
