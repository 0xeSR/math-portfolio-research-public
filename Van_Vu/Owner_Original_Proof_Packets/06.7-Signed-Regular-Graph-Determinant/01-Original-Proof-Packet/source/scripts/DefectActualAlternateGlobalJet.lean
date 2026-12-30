import scripts.DefectActualAlternateFiniteDrift
/-! The *polynomial* used to release the paired chart is uniformly
bounded on the height-local source event itself, including rejected
marked pairs. We never extend the rational old-edge cavity there. -/
noncomputable section
open Matrix Metric LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualWeightedCross
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceRescaling Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualClippedChartGuards Vu.DefectActualAlternateLinearMean Vu.DefectActualAlternateCoordinates
 Vu.DefectAlternateNumeratorJet Vu.DefectActualAlternateRational Vu.DefectActualAlternateFiniteDrift
namespace Vu.DefectActualAlternateGlobalJet
abbrev Dom:=ℂ × ℂ × X
def jfun (w:Dom):ℂ:=jet w.1 w.2.1 1 w.2.2
theorem cont:Continuous jfun:=by unfold jfun jet n1 n2 d1 l;fun_prop
theorem bounded (B:ℝ):∃M:ℝ,0≤M ∧∀(m p:ℂ)(x:X),‖m‖≤1→‖p‖≤1→‖x‖≤B+1→‖jet m p 1 x‖≤M:=by
  let U:=closedBall (0:ℂ) 1;let W:=closedBall (0:X) (B+1)
  have hu:IsCompact U:=isCompact_closedBall _ _;have hw:IsCompact W:=isCompact_closedBall _ _
  obtain ⟨M,h⟩:=(hu.prod (hu.prod hw)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max 0 M,le_max_left ..,?_⟩;intro m p x hm hp hx
  exact (h (m,p,x) ⟨by simpa only [U,mem_closedBall,dist_zero_right] using hm,
    by simpa only [U,mem_closedBall,dist_zero_right] using hp,by simpa only [W,mem_closedBall,dist_zero_right] using hx⟩).trans (le_max_right ..)
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem dev_norm (t:Proposal N d) (η:ℝ) (m p:ℂ) (B:ℝ) (hB:0≤B) (hm:‖m‖≤1) (hp:‖p‖≤1)
    (h:∀i j,‖(shifted (graphOf t) η)⁻¹ i j‖≤B):‖dev t η m p‖≤B+1:=by
  have hc:‖coords t η‖≤B:=by apply (pi_norm_le_iff_of_nonneg hB).mpr;intro k;fin_cases k <;> exact h _ _
  have ht:‖Vu.DefectActualAlternateRational.tree m p‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro k
    fin_cases k <;> first | exact hm | exact hp | exact (by change ‖(0:ℂ)‖≤1;norm_num)
  rw [entries];exact (norm_sub_le ..).trans (add_le_add hc ht)
theorem actual (d:ℕ) (B:ℝ) (hB:0≤B):∃M:ℝ,0≤M ∧∀(N l R:ℕ)(η a C:ℝ)(hd:3≤d)(_hη:0<η),
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  4*l+1≤R → (error a C d N l (param d η)+finiteReferenceConstant d)/factor d≤B →
  ∀t:Proposal N d,Ω R P (graphOf t) → ‖V η t‖≤M:=by
  obtain ⟨M,hM,hw⟩:=bounded B;refine ⟨M,hM,?_⟩
  intro N l R η a C hd hη P hR hb t hg
  have hm:=center_norm d η hd hη;have hh:=cavity_norm d η hd hη
  have hp:‖p₀ d η‖≤1:=by unfold p₀;rw [norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm hh (norm_nonneg _) zero_le_one
  exact hw _ _ _ hm hp (dev_norm t η _ _ B hB hm hp (fun i j=>(literal_global _ hd η hη a C l R hR hg.1 hg.2 i j).trans hb))
#print axioms cont
#print axioms bounded
#print axioms dev_norm
#print axioms actual
end Vu.DefectActualAlternateGlobalJet
