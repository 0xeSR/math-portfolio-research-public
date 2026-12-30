import scripts.DefectHighHeightStart
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Actual uniform graph normalized characteristic function at fixed high
height, with explicit finite error and no random-matrix asymptotic input. -/
noncomputable section
open scoped Classical BigOperators ENNReal
open MeasureTheory ProbabilityTheory LocalLaw
namespace Vu.DefectHighHeightChar
open Vu.DefectHighHeightStart Vu.DefectLevyBridge
open Vu.DefectUniformGraphEndpoint hiding RegularGraph
open Vu.DefectUniformGraphEndpoint renaming RegularGraph → EndpointGraph

theorem phase_one_bound (u x : ℝ) : ‖phase u x-1‖≤2*|u| * |x| := by
  let z : ℂ := ((u*x:ℝ):ℂ)*Complex.I
  have hz : ‖z‖=|u| * |x| := by simp [z,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  by_cases h : ‖z‖<1
  · have hb := Complex.locally_lipschitz_exp (r:=1) (by norm_num) (by norm_num) 0 z (by simpa using h)
    simpa [phase,z,Complex.exp_zero,hz,mul_assoc,show (1:ℝ)+1=2 by norm_num] using hb
  · have he : 1≤|u| * |x| := by rw [←hz]; exact le_of_not_gt h
    have ht : ‖phase u x-1‖≤2 := (norm_sub_le _ _).trans_eq (by simp [phase_norm];norm_num)
    nlinarith

theorem endpoint_integral_mean {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (f : A→ℝ) :
    (∫ a,f a ∂finiteUniform A) = (∑ a,f a)/(Fintype.card A:ℝ) := by
  rw [finiteUniform,integral_smul_measure,integral_finset_sum_measure (fun _ _ => integrable_dirac)]
  simp [integral_dirac,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem actual_high_char_bound {N d : ℕ} [Nonempty (EndpointGraph N d)]
    (hd : 3≤d) (hN : 0<N) (H b u : ℝ) (hH : 0<H)
    (hdH : (d:ℝ)<H) (hR : R d<H) (hb : 0<b) :
    ‖charFun (graphLawMap N d (fun g=>(smoothedLogDet g H-(N:ℝ)*treePotential d H)/b) : Measure ℝ) u-1‖≤
      (2 * |u| / b)*((C d*ratio d H/2)/(1-ratio d H)) := by
  classical
  letI : Nonempty (RegularGraph N d) := by exact ⟨Classical.choice (inferInstance : Nonempty (EndpointGraph N d))⟩
  let f : EndpointGraph N d→ℝ := fun g=>smoothedLogDet g H-(N:ℝ)*treePotential d H
  rw [char_graphLawMap]
  change ‖(∫ g,phase u (f g/b) ∂regularGraphLaw N d)-1‖≤_
  have hconst : (∫ _g : EndpointGraph N d,(1:ℂ) ∂regularGraphLaw N d)=1 := by simp
  rw [←hconst,←integral_sub Integrable.of_finite Integrable.of_finite]
  calc
    _ ≤ ∫ g,‖phase u (f g/b)-1‖ ∂regularGraphLaw N d := norm_integral_le_integral_norm _
    _ ≤ ∫ g,(2 * |u| / b)*|f g| ∂regularGraphLaw N d := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro g
      have h := phase_one_bound u (f g/b)
      rw [abs_div,abs_of_pos hb] at h
      convert h using 1; ring
    _ = (2 * |u| / b)*((∑ g : EndpointGraph N d, |f g|)/(Fintype.card (EndpointGraph N d):ℝ)) := by
      rw [integral_const_mul,regularGraphLaw,endpoint_integral_mean]
    _ ≤ _ := mul_le_mul_of_nonneg_left (actual_tree_center_mean_bound hd hN H hH hdH hR) (by positivity)
#print axioms phase_one_bound
#print axioms endpoint_integral_mean
#print axioms actual_high_char_bound
end Vu.DefectHighHeightChar
