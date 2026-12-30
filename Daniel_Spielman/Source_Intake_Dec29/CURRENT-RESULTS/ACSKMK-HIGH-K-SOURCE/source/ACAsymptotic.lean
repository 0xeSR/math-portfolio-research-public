import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Asymptotics
namespace ACAsymptotic

theorem log_power_eventually_lt_rpow (s t c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ t < c * x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop t hs).bound (half_pos hc)
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hp : 0 < x ^ s := Real.rpow_pos_of_pos hx0 _
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg hp.le] at hx
  exact lt_of_le_of_lt hx (mul_lt_mul_of_pos_right (half_lt_self hc) hp)

theorem low_budget_polylog_defeated (C D : ℝ) (hC : 0 < C) (hD : 1 ≤ D) :
    ∀ᶠ r : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ D * r ^ (6:ℕ) →
      C * (Real.log m)^2 < r/6 := by
  have hc : 0 < 1 / (6 * C * 49) := by positivity
  have h := log_power_eventually_lt_rpow 1 2 (1 / (6*C*49)) zero_lt_one hc
  filter_upwards [h, eventually_ge_atTop D, eventually_gt_atTop (1:ℝ)] with r hr hDr hr1
  intro m hm hmr
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hlogr : 0 ≤ Real.log r := (Real.log_pos hr1).le
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hlogbound : Real.log m ≤ 7 * Real.log r := by
    have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have he : m ≤ r ^ (7:ℕ) := by
      calc
        m ≤ D * r ^ (6:ℕ) := hmr
        _ ≤ r * r ^ (6:ℕ) := mul_le_mul_of_nonneg_right hDr (by positivity)
        _ = _ := by ring
    simpa [Real.log_pow] using (Real.log_le_log hmpos he)
  have hsq : (Real.log m)^2 ≤ 49*(Real.log r)^2 := by nlinarith
  rw [Real.rpow_one, Real.rpow_two] at hr
  have he : C * (49 * (Real.log r)^2) < r/6 := by
    have h := mul_lt_mul_of_pos_left hr (show 0<C*49 by positivity)
    convert h using 1 <;> field_simp <;> ring
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq hC.le) he

theorem inverse_polylog_beats_poly_failure (q δ c C : ℝ) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ n : ℝ in atTop, C / n ^ δ < c / (Real.log n) ^ q := by
  have h := log_power_eventually_lt_rpow δ q (c/C) hδ (div_pos hc hC)
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with n hn hn1
  have hnpos : 0 < n := lt_trans zero_lt_one hn1
  have h1 : 0 < n^δ := Real.rpow_pos_of_pos hnpos _
  have h2 : 0 < (Real.log n)^q := Real.rpow_pos_of_pos (Real.log_pos hn1) _
  apply (div_lt_div_iff₀ h1 h2).2
  have hh := mul_lt_mul_of_pos_left hn hC
  convert hh using 1
  field_simp

#print axioms log_power_eventually_lt_rpow
#print axioms low_budget_polylog_defeated
#print axioms inverse_polylog_beats_poly_failure
end ACAsymptotic
