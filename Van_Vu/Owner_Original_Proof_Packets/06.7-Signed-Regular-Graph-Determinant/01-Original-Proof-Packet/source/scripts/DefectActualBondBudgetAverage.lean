import scripts.DefectActualPhysicalBondBudget
import scripts.DefectActualNativeMomentWindow
import scripts.DefectActualTraceScaledPoint
/-! The conditional singly deleted bond mean, integrated over true source
graphs, quantitatively reduces to the sharp trace-square gate, the true
old-edge variances/one-bond Ward score, and the unconditional local bad fraction. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualBicyclicFlux Vu.DefectActualEdgeResolventMoments Vu.DefectActualPhysicalBondBudget
 Vu.DefectActualNativeMomentWindow Vu.DefectActualUnclippedOldBlock Vu.DefectActualEnsembleFirstVariance
 Vu.DefectActualLocalStarScale Vu.DefectActualSourceRescaling
namespace Vu.DefectActualBondBudgetAverage
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def score (N d R r:ℕ) (η:ℝ) (P:Graph N d→Prop):ℝ:=
  𝔼 G:Graph N d,if good R G ∧ P G then ‖av G η r‖^2 else 0
theorem coef (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η) (h1:η≤1):
    let m:=center d η;let p₀:= -m*g d η
    ‖(1-2*p₀)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*m‖≤5:=by
  intro m p₀
  have hm:=center_norm d η hd hη;have hh:=cavity_norm d η hd hη
  have hp:‖p₀‖≤1:=by rw [show ‖p₀‖=‖m‖*‖g d η‖ by simp [p₀]];simpa only [one_mul] using mul_le_mul hm hh (norm_nonneg _) zero_le_one
  have hz:‖((η:ℂ)*Complex.I)/(d:ℂ)‖≤1:=by
    rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη,Complex.norm_natCast]
    apply (div_le_one (by exact_mod_cast (show 0<d by omega))).mpr
    exact h1.trans (by exact_mod_cast (show 1≤d by omega))
  have hcoef:‖1-2*p₀‖≤3:=by have hw:=norm_sub_le (1:ℂ) (2*p₀);rw [norm_one,norm_mul,Complex.norm_ofNat] at hw;linarith
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_ofNat];linarith only [mul_le_mul hcoef hz (norm_nonneg _) (by norm_num : (0:ℝ)≤3),hm]
set_option maxHeartbeats 1000000 in
theorem actual (N d l R:ℕ) (η γ a C:ℝ) (hd:3≤d) (hN:0<N) (hη:0<η) (h1:η≤1):
  let r:=radius d γ η;let ε:=error a C d N l (param d η);let E:=err d r η ε;let B:=(ε+finiteReferenceConstant d)/factor d
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  r≤l → 4*l+1≤R → 0≤E → E≤1/16 →
    score N d R r η P≤8*(25*Vu.DefectActualTraceScaledPoint.energy N d R η+
      (4*E^2*(old N d R η P (0,true) (0,true)+old N d R η P (0,false) (0,true))+
       128*E^2*(𝔼 G:Graph N d,edgeScore G η P R)+25*(B+1)^2*Vu.DefectActualCommonStarScale.bad N d 1 γ η)):=by
  intro r ε E B P hr hR hE hE1
  let t:=fun (G:Graph N d)=>if good R G then ‖signal G η-center d η‖^2 else 0
  let u:=fun (i j:Vu.DefectActualPairedEntryCap.I 1) (G:Graph N d)=>if good R G ∧ P G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0
  have row(G:Graph N d):(if good R G ∧ P G then ‖av G η r‖^2 else 0)≤8*(25*t G+
      (4*E^2*(u (0,true) (0,true) G+u (0,false) (0,true) G)+128*E^2*edgeScore G η P R+25*(B+1)^2*point G γ η)):=by
    by_cases hg:good R G ∧ P G
    · simp only [if_pos hg,t,if_pos hg.1,u]
      have hw:=Vu.DefectActualPhysicalBondBudget.actual G η γ a C hd hN hη l R hr hR hg.1 hg.2 hE hE1
      have hK:=coef d η hd hη h1
      apply hw.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hK 2).trans (by norm_num)) (sq_nonneg _)
    · simp only [if_neg hg,u,zero_add,mul_zero,zero_add]
      have ht:0≤t G:=by unfold t;split <;> positivity
      have he:0≤edgeScore G η P R:=Finset.expect_nonneg (fun e _=>by split <;> positivity)
      have hp:0≤point G γ η:=Finset.expect_nonneg (fun _ _=>by unfold Vu.DefectActualNormalizedFirstVariance.bad;split <;> norm_num)
      positivity
  have hh:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>row G)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (base_bad hN (by omega) γ η) (by positivity)
#print axioms coef
#print axioms actual
end Vu.DefectActualBondBudgetAverage
