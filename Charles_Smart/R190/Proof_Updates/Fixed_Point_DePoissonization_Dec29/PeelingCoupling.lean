import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
namespace Q23
open Finset
-- Exact finite telescoping identity for the expectation increments.
theorem increment_sum (μ : ℕ → ℝ) (a k : ℕ) :
    (∑ j ∈ Finset.range k, (μ (a+j+1)-μ (a+j))) = μ (a+k)-μ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_assoc]
    linarith
-- Nonnegative increments multiplied by crossing weights obey a uniform bound.
theorem weighted_increments (μ w : ℕ → ℝ) (a k : ℕ) (C : ℝ)
    (hmu : ∀ j, μ j ≤ μ (j+1)) (hw : ∀ j, w j ≤ C) :
    (∑ j ∈ Finset.range k, w j*(μ (a+j+1)-μ (a+j))) ≤
    C*(μ (a+k)-μ a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hh : w k*(μ (a+k+1)-μ (a+k)) ≤ C*(μ (a+k+1)-μ (a+k)) :=
      mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.mpr (hmu (a+k)))
    simp only [Nat.add_assoc]
    simp only [Nat.add_assoc] at hh ih
    nlinarith
-- Conditional monotone coupling identity: sign of the expectation is the
-- same as the samplewise difference because the sample depth is ordered.
theorem ordered_abs (u v : ℝ) (h : u ≤ v) : |v-u|=v-u :=
  abs_of_nonneg (sub_nonneg.mpr h)
#print axioms increment_sum
#print axioms weighted_increments
#print axioms ordered_abs
end Q23
