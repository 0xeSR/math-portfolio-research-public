import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Vu.DefectSpectralLogDeriv

/-! Absolute power-series identity for the fixed large-imaginary-height
spectral logarithm. Finite sums then reduce to even spectral moments. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectSpectralLogDeriv
namespace Vu.DefectLogSeries

def logSeriesTerm (x eta : ℝ) (k : ℕ) : ℝ :=
  (-1/2 : ℝ) * ((- (x/eta)^2)^(k+1)/(k+1))

theorem logSeries_summable (x eta : ℝ) (heta : 0<eta) (hx : |x|<eta) :
    Summable (logSeriesTerm x eta) := by
  have hratio : |x/eta| < 1 := by
    rw [abs_div,abs_of_pos heta,div_lt_iff₀ heta]
    simpa using hx
  have hz : |-(x/eta)^2|<1 := by
    rw [abs_neg,abs_pow]
    have h : |x/eta|^2 < (1:ℝ)^2 :=
      (sq_lt_sq₀ (abs_nonneg _) zero_le_one).2 hratio
    simpa using h
  exact ((Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left (-1/2)).summable

theorem logTerm_series (x eta : ℝ) (heta : 0<eta) (hx : |x|<eta) :
    logTerm x eta = Real.log eta + ∑' k, logSeriesTerm x eta k := by
  have hratio : |x/eta| < 1 := by
    rw [abs_div,abs_of_pos heta,div_lt_iff₀ heta]
    simpa using hx
  have hz : |-(x/eta)^2|<1 := by
    rw [abs_neg,abs_pow]
    have h : |x/eta|^2 < (1:ℝ)^2 :=
      (sq_lt_sq₀ (abs_nonneg _) zero_le_one).2 hratio
    simpa using h
  have hsum := ((Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left (-1/2)).tsum_eq
  change (∑' k, logSeriesTerm x eta k) =
    (-1/2:ℝ)*(-Real.log (1- -(x/eta)^2)) at hsum
  rw [hsum]
  unfold logTerm
  have hsplit : x^2+eta^2 = eta^2*(1- -(x/eta)^2) := by
    field_simp [ne_of_gt heta]
    <;> ring
  have hpos : 0 < 1- -(x/eta)^2 := by nlinarith [sq_nonneg (x/eta)]
  rw [hsplit,Real.log_mul (pow_ne_zero _ heta.ne') hpos.ne',Real.log_pow]
  ring

theorem finite_logTerm_series {n : Type*} [Fintype n] (x : n→ℝ)
    (eta : ℝ) (heta : 0<eta) (hx : ∀ i, |x i|<eta) :
    (∑ i, logTerm (x i) eta) =
      (Fintype.card n:ℝ)*Real.log eta +
        ∑' k, ∑ i, logSeriesTerm (x i) eta k := by
  simp_rw [logTerm_series _ _ heta (hx _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [Summable.tsum_finsetSum (fun i _ => logSeries_summable (x i) eta heta (hx i))]

#print axioms logSeries_summable
#print axioms logTerm_series
#print axioms finite_logTerm_series
end Vu.DefectLogSeries
