import scripts.DefectActualLogCoordinateBounds
import scripts.DefectActualAlternateAcceptedRemainder
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualPairedEntryCap Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualAlternateLinearMean
 Vu.DefectActualAlternateCoordinates Vu.DefectActualAlternateRational Vu.DefectAlternateNumeratorJet
open Vu.DefectActualAlternateAcceptedRemainder
namespace Vu.DefectActualAcceptedLogJet
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def rows:Fin 10 → I 2:=![(0,false),(0,true),(0,false),(1,false),(1,true),(1,false),(0,false),(0,true),(0,false),(0,true)]
def cols:Fin 10 → I 2:=![(0,false),(0,true),(0,true),(1,false),(1,true),(1,true),(1,false),(1,true),(1,true),(1,false)]
theorem actual:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(s:Proposal N d)(η a C:ℝ)(r l R:ℕ)(hd:3≤d)(hη:0<η),
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P
  let m:=center d η;let p:=p₀ d η;let x:=dev s η m p
  r≤l → 4*l+1≤R → 0≤E → 168*E≤1/2 → ∀hh:guard q s,
  let w:=graphRatio (switchEquiv N d q) graphOf η s-1;let S:=∑i,‖x i‖^2;let Δ:=Real.log ‖graphRatio (switchEquiv N d q) graphOf η s‖
  ‖w‖≤K*‖x‖ ∧ |Δ-(w-(d1 m p x)^2/2).re|≤K*E*S ∧ |Δ|^3≤K*E*S:=by
  obtain ⟨K,hK,hw⟩:=Vu.DefectActualLogCoordinateBounds.log_jet
  refine ⟨K,hK,?_⟩;intro N d s η a C r l R hd hη P E q m p x hr hR hE hsmall hh
  have h₁:E≤1:=by linarith
  have hm:=center_norm d η hd hη;have hg:=cavity_norm d η hd hη
  have hp:‖p‖≤1:=by unfold p p₀;rw [norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm hg (norm_nonneg _) zero_le_one
  have hq:Vu.DefectActualAlternateNumerator.q m m p=0:=by
    have hz:=Vu.DefectActualMeanBondPolynomial.center_zero m (g d η) (center_law d η hd hη)
    change (1-(-m*g d η))*(-m*g d η)+m*m=0;linear_combination hz
  have he:=cap s hd η a C hη r l R hr hR hE hh
  have hr':graphRatio (switchEquiv N d q) graphOf η s=den m p 1 x:=by
    rw [graphRatio_accepted_compression _ _ _ hη hh.1 hh.2,actual_switch_det_polynomial]
    dsimp only [x];rw [entries,(evaluated (coords s η) m p).2];rfl
  have hc:=Vu.DefectActualChartLogCap.ratio_cap s hd η a C hη r l R hr hR hE h₁
  change ‖graphRatio (switchEquiv N d q) graphOf η s-1‖≤168*E at hc
  have hc':‖den m p 1 x-1‖≤1/2:=by rw [←hr'];exact hc.trans hsmall
  have hz:=hw m p x E hq hm hp he h₁ hc'
  rw [←hr',show 1+(graphRatio (switchEquiv N d q) graphOf η s-1)=graphRatio (switchEquiv N d q) graphOf η s by ring] at hz
  exact hz
#print axioms actual
end Vu.DefectActualAcceptedLogJet
