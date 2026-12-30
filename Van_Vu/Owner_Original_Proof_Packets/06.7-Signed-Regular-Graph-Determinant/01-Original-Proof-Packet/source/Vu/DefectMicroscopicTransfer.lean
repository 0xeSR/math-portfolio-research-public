import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Algebraic bridge for the microscopic determinant smoothing estimate

This verifies the exact anti-inversion test, finite exchangeability identity,
inverse-ratio cancellation and quadratic bootstrap used in the smoothing
proof. The analytic conditional variance and capped scalar moments are not
assumed to have been proved here.
-/

open scoped BigOperators
namespace Vu.DefectMicroscopicTransfer

noncomputable def antiTest (z : ℂ) : ℂ :=
  (z-z⁻¹) / ((Complex.normSq z ^ 2 + Complex.normSq z⁻¹ ^ 2 + 2 : ℝ) : ℂ)

theorem antiTest_inv (z : ℂ) : antiTest z⁻¹ = - antiTest z := by
  unfold antiTest
  rw [inv_inv, add_comm (Complex.normSq z⁻¹ ^ 2), ← neg_sub, neg_div]

/-- Smooth polynomial-denominator formula for the anti-inversion test,
including the value at zero. -/
theorem antiTest_smooth_formula (z : ℂ) :
    antiTest z = (z^2-1) * (starRingEnd ℂ) z * (Complex.normSq z : ℂ) /
      (1 + (Complex.normSq z : ℂ)^2)^2 := by
  by_cases hz : z = 0
  · simp [hz, antiTest]
  · simp only [antiTest, Complex.normSq_inv, Complex.ofReal_add,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    let r : ℂ := (Complex.normSq z : ℂ)
    change (z-z⁻¹) / (r^2+(r⁻¹)^2+2) =
      (z^2-1) * (starRingEnd ℂ) z * r / (1+r^2)^2
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr
      (fun H => hz (Complex.normSq_eq_zero.mp H))
    have hrz : z * (starRingEnd ℂ) z = r := Complex.mul_conj z
    have hplus : 1+r^2 ≠ 0 := by
      dsimp [r]
      have H : (1:ℝ)+(Complex.normSq z)^2 ≠ 0 := by positivity
      exact_mod_cast H
    have hd : r^2+(r⁻¹)^2+2 = (1+r^2)^2/r^2 := by
      field_simp [hr] <;> ring
    have hn : z-z⁻¹ = (z^2-1)*(starRingEnd ℂ) z/r := by
      field_simp [hr, hz]
      rw [← hrz]
      ring
    rw [hd, hn]
    field_simp [hr, hplus] <;> ring

/-- Conditional acceptance is unnecessary: account for rejection by D=1
and apply the inverse relation on the entire finite proposal space. -/
theorem finite_exchangeability {ι : Type*} [Fintype ι]
    (τ : ι ≃ ι) (w F D : ι → ℂ)
    (hw : ∀ i, w (τ i) = w i)
    (hD : ∀ i, D (τ i) = (D i)⁻¹) :
    2 * (∑ i, w i * F i * antiTest (D i)) =
      ∑ i, w i * (F i - F (τ i)) * antiTest (D i) := by
  have hs : (∑ i, w i * F i * antiTest (D i)) =
      -(∑ i, w i * F (τ i) * antiTest (D i)) := by
    calc
      _ = ∑ i, w (τ i) * F (τ i) * antiTest (D (τ i)) :=
        (Equiv.sum_comp τ (fun i => w i * F i * antiTest (D i))).symm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hw, hD, antiTest_inv]
        ring
  calc
    _ = (∑ i, w i * F i * antiTest (D i)) -
        ∑ i, w i * F (τ i) * antiTest (D i) := by rw [two_mul, sub_eq_add_neg, ← hs]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Exact cancellation of the reciprocal determinant in a derivative
product; no bound on the reciprocal itself is needed. -/
theorem inverse_ratio_cancellation (D Dprime N g : ℂ)
    (hD : D ≠ 0) :
    (-Dprime / (N*D)) * g = -(g/D) * (Dprime/N) := by
  by_cases hN : N = 0
  · simp [hN]
  · field_simp [hD, hN] <;> ring

/-- The elementary Young inequality which upgrades the exchangeability
bound from U ≤ A√U+B to a second-moment estimate. -/
theorem square_root_bootstrap (U A B : ℝ) (hU : 0 ≤ U)
    (h : U ≤ A * Real.sqrt U + B) : U ≤ A^2 + 2*B := by
  have hprod : A * Real.sqrt U ≤ (U + A^2)/2 := by
    nlinarith [sq_nonneg (Real.sqrt U - A), Real.sq_sqrt hU]
  linarith

theorem microscopic_second_moment_bootstrap (U a b t e : ℝ)
    (hU : 0 ≤ U)
    (h : U ≤ (a/t)*Real.sqrt U+b/t^2+e) :
    U ≤ (a^2+2*b)/t^2+2*e := by
  have H := square_root_bootstrap U (a/t) (b/t^2+e) hU (by linarith)
  calc
    _ ≤ (a/t)^2+2*(b/t^2+e) := H
    _ = _ := by ring

#print axioms antiTest_inv
#print axioms antiTest_smooth_formula
#print axioms finite_exchangeability
#print axioms inverse_ratio_cancellation
#print axioms microscopic_second_moment_bootstrap

end Vu.DefectMicroscopicTransfer
