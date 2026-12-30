import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Deterministic integrable error bounds for the mesoscopic transport

These lemmas handle the powers near zero and arbitrary fixed logarithmic
factors in the bad-proposal probability ledger. The probability estimates
that give the ledgers are separate analytic hypotheses.
-/

open MeasureTheory Set intervalIntegral
namespace Vu.DefectErrorLedger

theorem integrable_power_bound (lo hi gamma : ℝ)
    (hlo : 0 ≤ lo) (hgamma : gamma < 1) :
    (∫ x in lo..hi, x ^ (-gamma)) ≤ hi ^ (1-gamma)/(1-gamma) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < -gamma))]
  rw [show -gamma + 1 = 1-gamma by ring]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg hlo _)) (by linarith)

theorem logarithmic_band (lo hi : ℝ) (hlo : 0 < lo) (hhi : 0 < hi) :
    (∫ x in lo..hi, x⁻¹) = Real.log (hi/lo) :=
  integral_inv_of_pos hlo hhi

theorem log_factor_absorbed (x delta : ℝ) (k : ℕ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hd : 0 < delta) :
    Real.log (1+1/x)^k ≤ ((2:ℝ)^delta/delta)^k * x ^ (-delta*(k:ℝ)) := by
  have hxarg : 0 ≤ 1+1/x := by positivity
  have hxlog : 0 ≤ Real.log (1+1/x) := Real.log_nonneg (by linarith [div_nonneg (by norm_num : 0 ≤ (1:ℝ)) hx.le])
  have hxle : 1+1/x ≤ 2/x := by
    apply (le_div_iff₀ hx).mpr
    calc
      _ = x+1 := by field_simp
      _ ≤ 2 := by linarith
  have hterm : Real.log (1+1/x) ≤ ((2:ℝ)^delta/delta)*x^(-delta) := by
    calc
      _ ≤ (1+1/x)^delta/delta := Real.log_le_rpow_div hxarg hd
      _ ≤ (2/x)^delta/delta := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hxarg hxle hd.le) hd.le
      _ = _ := by rw [Real.div_rpow (by norm_num) hx.le, Real.rpow_neg hx.le]; ring
  calc
    _ ≤ (((2:ℝ)^delta/delta)*x^(-delta))^k :=
      pow_le_pow_left₀ hxlog hterm _
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hx.le]

theorem logarithmic_band_error (lo hi alpha eps : ℝ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (ha : 0 < alpha) (heps : 0 ≤ eps) :
    (∫ x in lo..hi, x ^ (alpha-1)) + eps * Real.log (hi/lo)
      ≤ hi^alpha/alpha + eps*Real.log (hi/lo) := by
  have H := integrable_power_bound lo hi (1-alpha) hlo.le (by linarith)
  rw [show -(1-alpha) = alpha-1 by ring, show 1-(1-alpha) = alpha by ring] at H
  linarith

#print axioms integrable_power_bound
#print axioms logarithmic_band
#print axioms log_factor_absorbed
#print axioms logarithmic_band_error

end Vu.DefectErrorLedger
