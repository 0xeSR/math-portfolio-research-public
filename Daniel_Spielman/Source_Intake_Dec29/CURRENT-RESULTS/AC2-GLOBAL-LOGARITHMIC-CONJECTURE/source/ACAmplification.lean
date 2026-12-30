import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace ACAmplification

theorem no_success_exp_bound (q:ℝ) (hQ:q≤1) (R:ℕ) (hRq:1≤(R:ℝ)*q) :
    (1-q)^R ≤ Real.exp (-1) := by
  calc
    (1-q)^R ≤ (Real.exp (-q))^R :=
      pow_le_pow_left₀ (sub_nonneg.mpr hQ) (Real.one_sub_le_exp_neg q) R
    _ = Real.exp ((R:ℝ)*(-q)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)

theorem joint_probability_constant (q p : ℝ) (hQ : q ≤ 1) (R : ℕ)
    (hRq : 1 ≤ (R:ℝ)*q) (hp : (1-(1-q)^R)/2 ≤ p) :
    (1-Real.exp (-1))/2 ≤ p := by
  have h := no_success_exp_bound q hQ R hRq
  linarith

#print axioms no_success_exp_bound
#print axioms joint_probability_constant
end ACAmplification
