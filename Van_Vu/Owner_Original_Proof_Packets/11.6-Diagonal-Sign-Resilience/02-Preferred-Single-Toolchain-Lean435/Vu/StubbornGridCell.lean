module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Vu.PortSupport

@[expose] public section

/-! Deterministic Gaussian cell majorant and the exact normalization powers
in the signed slack-grid high moment. Integrating over cells and summing the
classified moment are separate steps. -/
namespace Vu.StubbornGridCell
open Finset
open scoped BigOperators
noncomputable section

theorem cell_square_bound {k : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (theta : Fin k → ℝ) (t : Fin k → ℤ)
    (hr : ∀ i, |theta i - h * (t i : ℝ)| ≤ h/2) :
    h^2/2 * (∑ i, (t i : ℝ)^2) - (k : ℝ)*h^2/4 ≤ ∑ i, theta i^2 := by
  have hpoint (i : Fin k) :
      h^2/2 * (t i : ℝ)^2 - h^2/4 ≤ theta i^2 := by
    have hsq := mul_le_mul (hr i) (hr i) (abs_nonneg _) (by positivity : 0 ≤ h/2)
    have hsq' : |theta i - h * (t i : ℝ)|^2 ≤ (h/2)^2 := by nlinarith [hsq]
    rw [sq_abs] at hsq'
    nlinarith [hsq', sq_nonneg (2 * theta i - h * (t i : ℝ))]
  calc
    _ = ∑ i : Fin k, (h^2/2 * (t i : ℝ)^2 - h^2/4) := by
      rw [sum_sub_distrib, ← mul_sum]
      simp
      ring
    _ ≤ _ := sum_le_sum (fun i _ => hpoint i)

theorem cell_gaussian_bound {k : ℕ} (n h : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (theta : Fin k → ℝ) (t : Fin k → ℤ)
    (hr : ∀ i, |theta i - h * (t i : ℝ)| ≤ h/2) :
    Real.exp (-2 * Real.pi^2*n*(∑ i, theta i^2)) ≤
      Real.exp (Real.pi^2*n*(k:ℝ)*h^2/2) *
        Real.exp (-Real.pi^2*n*h^2*(∑ i, (t i : ℝ)^2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h0 : 0 ≤ 2 * Real.pi^2 * n := by positivity
  have h := mul_le_mul_of_nonneg_left (cell_square_bound h hh theta t hr) h0
  linarith

theorem exact_normalization (N a k : ℝ) (hN : N ≠ 0)
    (ha : a ≠ 0) (hk : k ≠ 0) (d r : ℕ) :
    (N*a)^(d+r) * (1/(N*k))^r * (1/a)^d =
      N^d * (a/k)^r := by
  rw [pow_add, mul_pow, mul_pow, div_pow, div_pow, div_pow, one_pow, one_pow,
      mul_pow]
  field_simp [hN,ha,hk] <;> ring

#print axioms cell_square_bound
#print axioms cell_gaussian_bound
#print axioms exact_normalization
end
end Vu.StubbornGridCell
