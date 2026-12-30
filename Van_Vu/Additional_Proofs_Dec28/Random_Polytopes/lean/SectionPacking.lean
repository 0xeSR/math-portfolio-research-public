import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Vu
theorem dimensionFive (A D X b : ℝ)
    (h1 : b ≤ 2*A) (h2 : b ≤ A+D) (h3 : b ≤ 2-2*X-A)
    (h4 : 5*b ≤ 5-5*A+3*(1-D+X)) : 45*b ≤ 44 := by
  grind

end Vu
#print axioms Vu.dimensionFive
