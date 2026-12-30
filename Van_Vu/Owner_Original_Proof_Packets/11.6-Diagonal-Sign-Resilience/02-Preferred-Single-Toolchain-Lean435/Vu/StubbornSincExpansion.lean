module

public import Vu.StubbornFourierFinite
public import Vu.StubbornIntervalKernel
public import Mathlib.Analysis.Complex.Trigonometric
public import Vu.PortSupport

@[expose] public section

/-! Exact finite sign expansion of the product of cosine factors and of its
integral over a coefficient interval; this connects the averaged Fourier
moment to the sinc kernel of individual signed dot products. -/
namespace Vu.StubbornSincExpansion
open MeasureTheory Finset Complex intervalIntegral
open scoped BigOperators
noncomputable section

theorem cosine_sign_expansion {k : ℕ} (u : Fin k → ℝ) :
    (∏ i, (Real.cos (u i) : ℂ)) =
      (1/2 : ℂ)^k * ∑ s : Fin k → Bool,
        Complex.exp (∑ i, Vu.StubbornFourierFinite.signed (s i) (I * (u i : ℂ))) := by
  calc
    _ = ∏ i, ((Complex.exp (I * (u i : ℂ)) +
        Complex.exp (-(I * (u i : ℂ)))) * (1/2 : ℂ)) := by
      apply prod_congr rfl
      intro i _
      rw [Complex.ofReal_cos, Complex.cos]
      ring_nf
    _ = _ := by
      rw [prod_mul_distrib, Vu.StubbornFourierFinite.finite_sign_product]
      simp [mul_comm]

def signDot {k : ℕ} (s : Fin k → Bool) (theta : Fin k → ℝ) : ℝ :=
  ∑ i, if s i then theta i else -(theta i)

theorem cosine_signed_dot_expansion {k : ℕ} (x : ℝ) (theta : Fin k → ℝ) :
    (∏ i, (Real.cos (x * theta i) : ℂ)) =
      (1/2 : ℂ)^k * ∑ s : Fin k → Bool,
        Complex.exp (I * (signDot s theta : ℂ) * (x : ℂ)) := by
  rw [cosine_sign_expansion (fun i => x*theta i)]
  congr 1
  apply sum_congr rfl
  intro s _
  congr 1
  have hsign (i : Fin k) :
      Vu.StubbornFourierFinite.signed (s i) (I * ((x*theta i : ℝ) : ℂ)) =
        I * ((if s i then theta i else -(theta i) : ℝ) : ℂ) * (x : ℂ) := by
    cases hs : s i <;> simp [Vu.StubbornFourierFinite.signed, hs] <;> ring
  simp_rw [hsign, ← sum_mul, ← mul_sum]
  unfold signDot
  push_cast
  rfl

theorem interval_cosine_sign_expansion {k : ℕ} (l u : ℝ) (theta : Fin k → ℝ) :
    (∫ x : ℝ in l..u, ∏ i, (Real.cos (x * theta i) : ℂ)) =
      (1/2 : ℂ)^k * ∑ s : Fin k → Bool,
        ∫ x : ℝ in l..u, Complex.exp (I * (signDot s theta : ℂ) * (x : ℂ)) := by
  have hint : ∀ s : Fin k → Bool, s ∈ (univ : Finset (Fin k → Bool)) →
      IntervalIntegrable (fun x : ℝ => Complex.exp (I * (signDot s theta : ℂ) * (x : ℂ))) volume l u := by
    intro s _
    exact Continuous.intervalIntegrable (by fun_prop) l u
  simp_rw [cosine_signed_dot_expansion]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hint]


def uniformInterval (l u : ℝ) (f : ℝ → ℂ) : ℂ :=
  (∫ x : ℝ in l..u, f x) / ((u-l : ℝ) : ℂ)

def sincCap (L v : ℝ) : ℝ :=
  if v = 0 then 1 else min 1 (2 / (L * |v|))

theorem interval_exponential_cap (l u v : ℝ) (hlu : l < u) :
    ‖uniformInterval l u (fun x => Complex.exp (I * (v : ℂ) * (x : ℂ)))‖
      ≤ sincCap (u-l) v := by
  by_cases hv : v = 0
  · subst v
    simp only [uniformInterval, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, measureReal_def, sincCap, if_pos rfl]
    have hlen : ((u-l:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hlu.ne')
    have hone : (u-l) • (1 : ℂ) = ((u-l : ℝ) : ℂ) := by
      simp [Algebra.smul_def]
    rw [hone, div_self hlen]
    simp
  · rw [sincCap, if_neg hv]
    have hcR : (I*(v : ℂ)).re = 0 := by simp [Complex.mul_re]
    have hc : I*(v : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hv)
    have h := Vu.StubbornIntervalKernel.uniform_interval_character_bound l u hlu
      (I*(v:ℂ)) hcR hc
    simpa only [uniformInterval, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs] using h

theorem interval_cosine_kernel_cap {k : ℕ} (l u : ℝ) (hlu : l < u)
    (theta : Fin k → ℝ) :
    ‖uniformInterval l u (fun x => ∏ i, (Real.cos (x*theta i) : ℂ))‖ ≤
      (1/2 : ℝ)^k * ∑ s : Fin k → Bool, sincCap (u-l) (signDot s theta) := by
  unfold uniformInterval
  rw [interval_cosine_sign_expansion, mul_div_assoc, Finset.sum_div, norm_mul, norm_pow]
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
  rw [hhalf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ s : Fin k → Bool,
        ‖(∫ x : ℝ in l..u, Complex.exp (I * (signDot s theta : ℂ) * (x : ℂ))) /
          ((u-l:ℝ):ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum (fun s _ => interval_exponential_cap l u (signDot s theta) hlu)

#print axioms interval_exponential_cap
#print axioms interval_cosine_kernel_cap

#print axioms cosine_sign_expansion
#print axioms cosine_signed_dot_expansion
#print axioms interval_cosine_sign_expansion
end
end Vu.StubbornSincExpansion
