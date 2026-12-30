module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Vu.PortSupport

@[expose] public section

/-! Uniform intermediate-frequency averages. The period count starts at the
left endpoint, so only one extra full period is needed. -/
namespace Vu.StubbornCosineAverage
open Function MeasureTheory intervalIntegral
noncomputable section

/-- An arbitrary forward interval is bounded by its length in periods plus one. -/
theorem periodic_integral_bound {f : ℝ → ℝ} {P a b : ℝ}
    (hP : 0 < P) (hab : a ≤ b) (hp : Periodic f P)
    (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ((b-a)/P+1) * (∫ x in (0:ℝ)..P, f x) := by
  let k : ℤ := ⌈(b-a)/P⌉
  have hcover : b ≤ a + k • P := by
    have hk : (b-a)/P ≤ (k:ℝ) := Int.le_ceil _
    have hh := (div_le_iff₀ hP).mp hk
    rw [zsmul_eq_mul]
    linarith
  have hka : (k:ℝ) ≤ (b-a)/P+1 := (Int.ceil_lt_add_one _).le
  have hin : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hcont.intervalIntegrable u v
  have hnon : 0 ≤ ∫ x in (0:ℝ)..P, f x := integral_nonneg hP.le (fun x _ => hnn x)
  calc
    _ ≤ ∫ x in a..a+k • P, f x :=
      integral_mono_interval le_rfl hab hcover (Filter.Eventually.of_forall hnn) (hin _ _)
    _ = k • (∫ x in a..a+P, f x) := hp.intervalIntegral_add_zsmul_eq k a hin
    _ = (k:ℝ) * (∫ x in (0:ℝ)..P, f x) := by
      rw [hp.intervalIntegral_add_eq a 0, zero_add, zsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hka hnon

private theorem abs_cos_gaussian {x : ℝ} (hx : |x| ≤ Real.pi/2) :
    |Real.cos x| ≤ Real.exp (-(2/Real.pi^2)*x^2) := by
  have hmem : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := abs_le.mp hx
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hmem)]
  have hx' : |x| ≤ Real.pi := hx.trans (by linarith [Real.pi_pos])
  calc
    _ ≤ 1 - 2/Real.pi^2*x^2 := Real.cos_le_one_sub_mul_cos_sq hx'
    _ = -(2/Real.pi^2)*x^2 + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

theorem cosine_pi_periodic (v : ℕ) : Periodic (fun x : ℝ => |Real.cos x|^v) Real.pi := by
  intro x
  simp [Real.cos_add_pi]

theorem cosine_period_bound {v : ℕ} (hv : 0 < v) :
    (∫ x in (0:ℝ)..Real.pi, |Real.cos x|^v) ≤
    Real.sqrt (Real.pi^3/2) / Real.sqrt (v:ℝ) := by
  let b : ℝ := (2/Real.pi^2)*(v:ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hcont : Continuous (fun x : ℝ => |Real.cos x|^v) := by fun_prop
  have hgc : Continuous (fun x : ℝ => Real.exp (-b*x^2)) := by fun_prop
  have hhalf : -(Real.pi/2) ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have hshift := (cosine_pi_periodic v).intervalIntegral_add_eq 0 (-(Real.pi/2))
  simp only [zero_add] at hshift
  rw [show -(Real.pi/2)+Real.pi = Real.pi/2 by ring] at hshift
  rw [hshift]
  calc
    _ ≤ ∫ x in -(Real.pi/2)..Real.pi/2, Real.exp (-b*x^2) := by
      apply integral_mono_on hhalf (hcont.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)
      intro x hx
      have habs := abs_cos_gaussian (abs_le.mpr hx)
      calc
        _ ≤ (Real.exp (-(2/Real.pi^2)*x^2))^v := pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [b]
          ring
    _ ≤ ∫ x : ℝ, Real.exp (-b*x^2) := by
      rw [integral_of_le hhalf]
      exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
        (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
    _ = Real.sqrt (Real.pi / b) := integral_gaussian _
    _ = _ := by
      have he : Real.pi / b = (Real.pi^3/2)/(v:ℝ) := by
        dsimp [b]
        field_simp <;> ring
      rw [he, Real.sqrt_div (by positivity)]

/-- Uniform bound on a normalized cosine-power integral whenever the interval
contains at least a positive fixed amount of oscillation. -/
theorem cosine_average_bound {a b t c : ℝ} {v : ℕ}
    (hab : a < b) (hc : 0 < c) (hfreq : c ≤ |t| *(b-a)) (hv : 0 < v) :
    (∫ x in a..b, |Real.cos (t*x)|^v) / (b-a) ≤
      (1/Real.pi + 1/c) * (Real.sqrt (Real.pi^3/2) / Real.sqrt (v:ℝ)) := by
  let w := |t|
  let L := b-a
  let K := Real.sqrt (Real.pi^3/2) / Real.sqrt (v:ℝ)
  have hL : 0 < L := sub_pos.mpr hab
  have hw : 0 < w := by
    by_contra! h
    have hz : w = 0 := le_antisymm h (abs_nonneg _)
    change c ≤ w*L at hfreq
    rw [hz, zero_mul] at hfreq
    linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc' : c ≤ w*L := hfreq
  have hfunc : ∀ x : ℝ, |Real.cos (t*x)|^v = |Real.cos (w*x)|^v := by
    intro x
    by_cases ht : 0 ≤ t
    · simp [w, abs_of_nonneg ht]
    · have hn : t < 0 := lt_of_not_ge ht
      simp [w, abs_of_neg hn, neg_mul, Real.cos_neg]
  simp_rw [hfunc]
  have hscaled : (∫ x in a..b, |Real.cos (w*x)|^v) =
      w⁻¹ * (∫ x in w*a..w*b, |Real.cos x|^v) := by
    simpa only [smul_eq_mul] using
      (integral_comp_mul_left (f := fun x : ℝ => |Real.cos x|^v)
        (a := a) (b := b) hw.ne')
  have hdiff : 0 ≤ w*b-w*a := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hab.le hw.le)
  have hint : (∫ x in w*a..w*b, |Real.cos x|^v) ≤
      ((w*b-w*a)/Real.pi+1)*K := by
    calc
      _ ≤ ((w*b-w*a)/Real.pi+1)*(∫ x in (0:ℝ)..Real.pi, |Real.cos x|^v) :=
        periodic_integral_bound Real.pi_pos (mul_le_mul_of_nonneg_left hab.le hw.le)
          (cosine_pi_periodic v) (by fun_prop) (fun x => pow_nonneg (abs_nonneg _) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (cosine_period_bound hv) (by positivity)
  rw [hscaled]
  change w⁻¹ * (∫ x in w*a..w*b, |Real.cos x|^v) / L ≤ (1/Real.pi+1/c)*K
  calc
    _ ≤ w⁻¹ * (((w*b-w*a)/Real.pi+1)*K) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hw.le)) hL.le
    _ = (1/Real.pi+1/(w*L))*K := by
      have he : w*b-w*a = w*L := by dsimp [L]; ring
      rw [he]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add_right (one_div_le_one_div_of_le hc hc') _) hK

#print axioms cosine_average_bound
#print axioms periodic_integral_bound
#print axioms cosine_period_bound
end
end Vu.StubbornCosineAverage
