import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace R192Readout

-- Exact Lorentzian tail width algebra at the critical probability scale.
theorem lorentzian_tail (t L x : ℝ) (ht : 0 < t) (hL : 0 < L)
    (h : L*(x^2+t^2) < t) :
    L*t < 1 ∧ L^2*x^2 < 1 := by
  have hLx : 0 ≤ L*x^2 := mul_nonneg hL.le (sq_nonneg x)
  have h1 : L*t^2 < t := by nlinarith
  have h2 : L*t < 1 := by
    by_contra hn
    have hh : 1 ≤ L*t := le_of_not_gt hn
    have hh' := mul_le_mul_of_nonneg_right hh ht.le
    nlinarith
  have h3 : L*x^2 < t := by nlinarith [mul_nonneg hL.le (sq_nonneg t)]
  have h4 := mul_lt_mul_of_pos_left h3 hL
  exact ⟨h2, by nlinarith⟩

-- Exact scalar form of the evanescent free-mode recurrence.
theorem free_mode (r A : ℝ) (hr : r ≠ 0) (h : r^2-A*r+1=0) :
    r+r⁻¹ = A := by
  apply (mul_left_cancel₀ hr)
  rw [mul_add, mul_inv_cancel₀ hr]
  nlinarith

-- The p=2 special case of moment bootstrap (general p uses real powers).
theorem bootstrap_square (M A B X : ℝ)
    (hM : M=X^2)
    (h : M≤A+B*X) :
    M≤2*A+B^2 := by
  nlinarith [sq_nonneg (X-B)]

#print axioms lorentzian_tail
#print axioms free_mode
#print axioms bootstrap_square
end R192Readout
