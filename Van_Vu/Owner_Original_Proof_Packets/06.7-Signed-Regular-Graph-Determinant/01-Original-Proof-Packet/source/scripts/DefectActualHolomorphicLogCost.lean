import scripts.DefectActualSwitchPairResponses
import scripts.DefectActualNativeMomentLedger
/-! Real variance alone cannot bound the holomorphic d1² term in the
logarithm. Here its actual complex square is compared with the
holomorphic physical deleted-square, retaining the needed small factor. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualSourceRescaling Vu.DefectActualOrdinaryRejection Vu.DefectActualDeletedPairComparison
 Vu.DefectActualAlternateLinearMean Vu.DefectActualAlternateRational Vu.DefectActualCompressedCoordinates
 Vu.DefectActualPhysicalLinearCoordinates Vu.DefectKestenMcKayCavityGlue Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualHolomorphicLogCost
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def v (η:ℝ) (s:Proposal N d):ℂ:=d1 (center d η) (p₀ d η) (dev s η (center d η) (p₀ d η))
def w (η:ℝ) (s:Proposal N d):ℂ:=2*((1-(g d η)^2)⁻¹)*mix (cut s η)
theorem actual:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(s:Proposal N d)(η a₀ C:ℝ)(r l R:ℕ)(hd:3≤d)(hη:0<η),
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a₀ l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a₀ C d N l (param d η));let q:=admiss R r P;let x:=dev s η (center d η) (p₀ d η)
  r≤l → 4*l+1≤R → 0≤E → 168*E≤1/2 → guard q s →
  ‖(v η s)^2-(w η s)^2‖≤K*E*∑j,‖x j‖^2:=by
  obtain ⟨K,hK,hh⟩:=Vu.DefectActualLogCoordinateBounds.bound
  let A:ℝ:=4227072;have hA:0≤A:=by norm_num [A]
  refine ⟨A*(2*K+A),by positivity,?_⟩;intro N d s η a₀ C r l R hd hη P E q x hr hR hE hs hg
  have hm:=center_norm d η hd hη;have htree:=cavity_norm d η hd hη
  have hp:‖p₀ d η‖≤1:=by unfold p₀;rw [norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm htree (norm_nonneg _) zero_le_one
  have hv:‖v η s‖≤K*‖x‖:=(hh (center d η) (p₀ d η) x hm hp).1
  have hdiff:‖v η s-w η s‖≤A*E*‖x‖:=(Vu.DefectActualDeletedPhysicalResponse.actual s hd η a₀ C hη r l R hr hR hE hs hg).1
  have he:E*‖x‖≤‖x‖:=mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hs])
  have hw:‖w η s‖≤(K+A)*‖x‖:=by
    have ht:=norm_sub_le (v η s) (v η s-w η s)
    rw [sub_sub_cancel] at ht;nlinarith only [ht,hv,hdiff,mul_le_mul_of_nonneg_left he hA]
  have hsum:‖v η s+w η s‖≤(2*K+A)*‖x‖:=by nlinarith only [norm_add_le (v η s) (w η s),hv,hw]
  rw [show (v η s)^2-(w η s)^2=(v η s-w η s)*(v η s+w η s) by ring,norm_mul]
  apply (mul_le_mul hdiff hsum (norm_nonneg _) (by positivity)).trans
  have ht:=mul_le_mul_of_nonneg_left (Vu.DefectAlternateNormedJet.sq_sup x) (show 0≤A*(2*K+A)*E by positivity)
  nlinarith only [ht]
#print axioms actual
end Vu.DefectActualHolomorphicLogCost
