import scripts.DefectActualContractedSwitchCovariance
import scripts.DefectActualWardReleasedWindow
import scripts.DefectActualInstantaneousVariance
/-! Identify the singular term entering the two actual switch moments
with the original kappa0 transport constant times a height-independent
geometry-masked characteristic function. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualClippedChartGuards Vu.DefectActualContractedSwitchCovariance Vu.DefectActualWardLeadingRelease
 Vu.DefectActualBicyclicFlux Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE
 Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualWardPoleToTransport
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def F (η c:ℝ) (G:Graph N d):ℂ:=phase c (centeredX η G)
def core (R:ℕ) (η c:ℝ):ℂ:=masked (good R) (F (N:=N) (d:=d) η c)
def pole (N d R:ℕ) (η c:ℝ):ℂ:=core (N:=N) (d:=d) R η c*((kappa0 d:ℂ)/(8*(η:ℂ)))
theorem core_cap (R:ℕ) (η c:ℝ):‖core (N:=N) (d:=d) R η c‖≤1:=by
  unfold core masked;apply Vu.DefectGeometryConditionedBand.expect_norm_le_one;intro G
  by_cases h:good R G <;> simp [h,F,phase_norm]
theorem repr (R:ℕ) (P:Graph N d→Prop) (η c:ℝ):
    θ R P η c=weight N d R P (F η c) η/(η:ℂ):=by
  unfold θ weight masked;rw [Finset.expect_div];apply Finset.expect_congr rfl;intro G _
  by_cases h:good R G ∧ P G <;> simp only [Ω,h,if_true,if_false,true_and,and_true,and_false,false_and,F,Complex.ofReal_div,zero_div];ring
theorem finite (R:ℕ) (P:Graph N d→Prop) (η c u:ℝ) (hd:3≤d) (hη:0<η)
   (h:‖weight N d R P (F η c) η-tree N d R (F η c) η‖/η≤u):
   ‖θ R P η c-pole N d R η c‖≤u+1:=by
  let S:=core (N:=N) (d:=d) R η c;let I':ℝ:=(center d η).im
  have hreal:|I'-kappa0 d/8|/η≤1:=by
    have hz:=Vu.DefectActualInstantaneousVariance.actual d η hd hη
    have he:8*|I'-kappa0 d/8|=|8*(center d η).im-kappa0 d|:=by
      calc
        _=|8*(I'-kappa0 d/8)|:=by rw [abs_mul,abs_of_pos (by norm_num:0<(8:ℝ))]
        _=_:=congrArg abs (by unfold I';ring)
    rw [div_le_iff₀ hη] at hz ⊢;rw [←he] at hz;linarith only [hz]
  have hA:‖θ R P η c-tree N d R (F η c) η/(η:ℂ)‖≤u:=by
    rw [repr,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη];exact h
  have hB:‖tree N d R (F η c) η/(η:ℂ)-pole N d R η c‖≤1:=by
    change ‖S*(I':ℂ)/(η:ℂ)-S*((kappa0 d:ℂ)/(8*(η:ℂ)))‖≤1
    rw [show S*(I':ℂ)/(η:ℂ)-S*((kappa0 d:ℂ)/(8*(η:ℂ)))=S*((((I'-kappa0 d/8):ℝ):ℂ)/(η:ℂ)) by push_cast;ring]
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hη]
    exact (mul_le_of_le_one_left (by positivity) (core_cap R η c)).trans hreal
  have ht:=dist_triangle (θ R P η c) (tree N d R (F η c) η/(η:ℂ)) (pole N d R η c)
  simp only [dist_eq_norm] at ht;exact ht.trans (add_le_add hA hB)
#print axioms core_cap
#print axioms repr
#print axioms finite
end Vu.DefectActualWardPoleToTransport
