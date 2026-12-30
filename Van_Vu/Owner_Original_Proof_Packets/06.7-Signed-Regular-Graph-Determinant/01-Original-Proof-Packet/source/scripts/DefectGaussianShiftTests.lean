import scripts.DefectGaussianBulkShift
import Mathlib.Tactic
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Vu.DefectGaussianShiftTests
open BourgadeHuang.RationalBulk Vu.DefectGaussianBulkShift

/-- Test integration under the *actual* translated particle measure, including
its normalization. No independent trace-Gaussian assertion is used. -/
theorem shift_test_integral {N : ℕ} (hN : 0<N) {β : ℝ} (hβ : 0<β) (h : ℝ)
    (F : (Fin N → ℝ) → ℝ) :
    (∫ x, F (x + fun _ => h) ∂gaussianBetaMeasure β N) =
      ∫ x, F x * rn β h x ∂gaussianBetaMeasure β N := by
  rw [gaussianBetaMeasure_integral hβ hN, gaussianBetaMeasure_integral hβ hN]
  simp only [smul_eq_mul]
  congr 1
  let g : Fin N → ℝ := fun _ => h
  let f := fun x : Fin N → ℝ => gaussianBetaDensity β N x * F (x+g)
  have ht := integral_sub_right_eq_self (μ := volume) f g
  change (∫ x, f x) = _
  rw [← ht]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [f]
  rw [sub_add_cancel]
  change gaussianBetaDensity β N (translated x h) * F x = _
  rw [density_shift hN]; ring

/-- The finite-law inequality in a form directly transferable by weak
convergence: the right-hand test is bounded whenever F is. -/
theorem shifted_test_young {N : ℕ} (hN : 0<N) {β : ℝ} (hβ : 0<β) (h : ℝ)
    (F : (Fin N → ℝ) → ℝ) (hF : Continuous F) (hF1 : ∀ x, |F x| ≤ 1)
    (a : ℝ) (ha : 0<a) :
    (∫ x, F (x + fun _ => h) ∂gaussianBetaMeasure β N) ≤
      a*Real.exp (β*h^2/2)+(1/(4*a))*(∫ x, (F x)^2 ∂gaussianBetaMeasure β N) := by
  let μ := gaussianBetaMeasure β N
  letI : IsProbabilityMeasure μ := gaussianBetaMeasure_probability hβ hN
  have hrn2 : Integrable (fun x : Fin N → ℝ => (rn β h x)^2) μ := by
    by_contra hb
    have hzero := integral_undef hb
    have he := rn_sq_integral hN hβ h
    change (∫ x, (rn β h x)^2 ∂μ) = Real.exp (β*h^2/2) at he
    exact (Real.exp_pos _).ne' (he.symm.trans hzero)
  have hf2 : Integrable (fun x => (F x)^2) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' (hF.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq' (abs_le.mp (hF1 x)).1 (abs_le.mp (hF1 x)).2).trans_eq (by norm_num)
  have hcont : Continuous (rn (N:=N) β h) := by unfold rn; fun_prop
  have hprod : Integrable (fun x => F x * rn β h x) μ := by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add hrn2).mono' (hF.mul hcont).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    change _ ≤ 1 + (rn β h x)^2
    have hrpos : 0 ≤ rn β h x := (Real.exp_pos _).le
    rw [abs_of_nonneg hrpos]
    nlinarith [mul_le_mul_of_nonneg_right (hF1 x) hrpos, sq_nonneg (rn β h x-1)]
  have rhs := (hrn2.const_mul a).add (hf2.const_mul (1/(4*a)))
  have hpoint (x : Fin N→ℝ) : F x*rn β h x ≤ a*(rn β h x)^2+(1/(4*a))*(F x)^2 := by
    have ha4 : 0 < 4*a := by positivity
    have h0 : F x*rn β h x-a*(rn β h x)^2 ≤ (F x)^2/(4*a) :=
      (le_div_iff₀ ha4).mpr (by nlinarith [sq_nonneg (2*a*rn β h x-F x)])
    linarith [show (1/(4*a))*(F x)^2 = (F x)^2/(4*a) by ring]
  rw [shift_test_integral hN hβ h]
  have hh := integral_mono hprod rhs hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add (hrn2.const_mul a) (hf2.const_mul _), integral_const_mul,
      integral_const_mul, rn_sq_integral hN hβ h] at hh
  exact hh

#print axioms shift_test_integral
#print axioms shifted_test_young
end Vu.DefectGaussianShiftTests
