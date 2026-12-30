module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Vu.PortSupport

@[expose] public section

/-! Uniform bounded-interval characteristic kernel estimate (sinc bound)
for the sign-specific high-moment proof. -/
namespace Vu.StubbornIntervalKernel
open MeasureTheory Complex intervalIntegral
noncomputable section

theorem pure_imaginary_exp_norm (c : ℂ) (hc : c.re = 0) (x : ℝ) :
    ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re, hc, Complex.ofReal_re, Complex.ofReal_im]
  simp

theorem uniform_interval_character_bound (l u : ℝ) (hlu : l < u)
    (c : ℂ) (hcR : c.re = 0) (hc : c ≠ 0) :
    ‖(∫ x : ℝ in l..u, Complex.exp (c * (x : ℂ))) / ((u-l : ℝ) : ℂ)‖
      ≤ min 1 (2 / ((u-l) * ‖c‖)) := by
  have hlen : 0 < u-l := sub_pos.mpr hlu
  have hnorm : ‖((u-l:ℝ):ℂ)‖ = u-l := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlen]
  have hfirst : ‖(∫ x : ℝ in l..u, Complex.exp (c * (x : ℂ))) /
      ((u-l:ℝ):ℂ)‖ ≤ 1 := by
    rw [norm_div, hnorm]
    apply (div_le_iff₀ hlen).2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := l) (b := u) (C := 1)
      (f := fun x : ℝ => Complex.exp (c * (x : ℂ)))
      (fun x _ => (pure_imaginary_exp_norm c hcR x).le)
    simpa [abs_of_pos hlen] using h
  have hsecond : ‖(∫ x : ℝ in l..u, Complex.exp (c * (x : ℂ))) /
      ((u-l:ℝ):ℂ)‖ ≤ 2 / ((u-l)*‖c‖) := by
    rw [integral_exp_mul_complex hc, norm_div, norm_div, hnorm, div_div]
    rw [mul_comm (u-l) ‖c‖]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      ‖Complex.exp (c * (u : ℂ)) - Complex.exp (c * (l : ℂ))‖ ≤
        ‖Complex.exp (c * (u : ℂ))‖ + ‖Complex.exp (c * (l : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [pure_imaginary_exp_norm c hcR, pure_imaginary_exp_norm c hcR]; norm_num
  exact le_min hfirst hsecond

#print axioms pure_imaginary_exp_norm
#print axioms uniform_interval_character_bound
end
end Vu.StubbornIntervalKernel
