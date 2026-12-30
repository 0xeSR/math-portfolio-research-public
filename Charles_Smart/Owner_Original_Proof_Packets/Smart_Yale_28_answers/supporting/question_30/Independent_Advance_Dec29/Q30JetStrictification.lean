import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Q30

-- Exact directional composition identity after inverse-gradient rescaling.
theorem transformed_margin (a b f h q : ℝ) (ha : 1 < a)
    (hb : 0 < b) (hf : 0 ≤ f) (hh : f ≤ h)
    (hq : 0 ≤ q) (hne : 0 < f + q) :
    f < a*h + b*q := by
  have ha0 : 0 < a := by linarith
  have hscale : a*f ≤ a*h := mul_le_mul_of_nonneg_left hh ha0.le
  by_cases hfp : 0 < f
  · have h1 : 0 < (a-1)*f := mul_pos (sub_pos.mpr ha) hfp
    have h2 : 0 ≤ b*q := mul_nonneg hb.le hq
    nlinarith
  · have hf0 : f = 0 := le_antisymm (le_of_not_gt hfp) hf
    have hqp : 0 < q := by linarith
    have h1 : 0 < b*q := mul_pos hb hqp
    nlinarith

-- Explicit uniform margin if either source or jet length squared is bounded below.
theorem uniform_margin (a b f h q δ c η : ℝ) (hδ : 0 < δ)
    (hc : 0 < c) (ha : 1+δ ≤ a)
    (hb : c ≤ b) (hf : 0 ≤ f) (hh : f ≤ h)
    (hq : 0 ≤ q) (hcover : η ≤ f ∨ η ≤ q) :
    f + (min δ c)*η ≤ a*h+b*q := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hscale : a*f ≤ a*h := mul_le_mul_of_nonneg_left hh ha0
  have hs : (1+δ)*f ≤ a*f := mul_le_mul_of_nonneg_right ha hf
  have ht : c*q ≤ b*q := mul_le_mul_of_nonneg_right hb hq
  have hmin0 : 0 ≤ min δ c := le_min hδ.le hc.le
  have hminδ : min δ c ≤ δ := min_le_left _ _
  have hminc : min δ c ≤ c := min_le_right _ _
  rcases hcover with hcover | hcover
  · have h1 := mul_le_mul_of_nonneg_left hcover hmin0
    have h2 := mul_le_mul_of_nonneg_right hminδ hf
    have h3 : 0 ≤ b*q := mul_nonneg hb0 hq
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hcover hmin0
    have h2 := mul_le_mul_of_nonneg_right hminc hq
    nlinarith

-- For an exactly classical normalized infinity solution at a critical point x,
-- a nonzero Hessian eigenvalue would force f(x) = -lambda by directional continuity.
theorem critical_eigenvalue_zero (eig f : ℝ) (h : -eig = f) (hf : f = 0) : eig = 0 := by
  linarith
#print axioms transformed_margin
#print axioms uniform_margin
#print axioms critical_eigenvalue_zero
end Q30
