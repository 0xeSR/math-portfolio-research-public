import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Q23Pointwise
-- Abstract Bessel inequality from nonnegativity of the projected residual.
theorem two_orthogonal_scores (V a b : ℝ)
    (h : 0 ≤ V - 2*a*a - 2*b*b + a*a + b*b) :
    a^2+b^2 ≤ V := by nlinarith
-- Dual square lower bound used before passing to weak distributional limits.
theorem square_dual (x y : ℝ) : 2*x*y-y^2 ≤ x^2 := by
  nlinarith [sq_nonneg (x-y)]
-- Orthogonal score components add, rather than requiring a choice between them.
theorem dual_two_scores (V a b c e : ℝ)
    (hV : a^2+b^2 ≤ V) :
    2*a*c-c^2+2*b*e-e^2 ≤ V := by
  have h1 := square_dual a c
  have h2 := square_dual b e
  linarith
#print axioms two_orthogonal_scores
#print axioms square_dual
#print axioms dual_two_scores
end Q23Pointwise
