module

public import Vu.StubbornUniformBoxes
public import Vu.StubbornIntermediateMoment
public import Vu.StubbornCosineAverage

@[expose] public section

namespace Vu.StubbornIntermediateBoxes
open MeasureTheory Finset
open scoped BigOperators ENNReal
open Vu.StubbornUniformBoxes Vu.StubbornIntermediateMoment
noncomputable section

theorem uniform_real_integral_eq_interval (l u : ℝ) (hlu : l < u) (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformMeasure l u) = (∫ x in l..u, f x)/(u-l) := by
  rw [uniformMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr hlu.le)),
    ← intervalIntegral.integral_of_le hlu.le]
  rw [smul_eq_mul]
  ring

theorem uniform_box_intermediate {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i < u i) (a b c : ℝ) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hwidth : ∀ i, c ≤ a*(u i-l i)) (v : ℕ) (hv : 0 < v) :
    (∫ z : Fin n → ℝ, ((∫ θ in a..b, ∏ i, |Real.cos (z i*θ)|)/(b-a))^v
        ∂Measure.pi (fun i => uniformMeasure (l i) (u i))) ≤
          ((1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ)))^n := by
  let ms : (i : Fin n) → MeasureSpace ℝ := fun i => ⟨uniformMeasure (l i) (u i)⟩
  let mx : MeasureSpace ℝ := ⟨uniformMeasure a b⟩
  have hp : ∀ i, @IsProbabilityMeasure ℝ (ms i).toMeasurableSpace (ms i).volume := by
    intro i
    exact ⟨uniformMeasure_univ _ _ (hlu i)⟩
  have hx : @IsProbabilityMeasure ℝ mx.toMeasurableSpace mx.volume :=
    ⟨uniformMeasure_univ _ _ hab⟩
  let q := (1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ))
  have hk : ∀ᵐ θ ∂uniformMeasure a b, ∀ i,
      (∫ z : ℝ, |Real.cos (z*θ)|^v ∂uniformMeasure (l i) (u i)) ≤ q := by
    have hs : ∀ᵐ θ ∂uniformMeasure a b, θ ∈ Set.Ioc a b := by
      unfold uniformMeasure
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
    filter_upwards [hs] with θ hθ i
    rw [uniform_real_integral_eq_interval _ _ (hlu i)]
    have ht : 0 < θ := ha.trans hθ.1
    have hf : c ≤ |θ| *(u i-l i) := by
      rw [abs_of_pos ht]
      exact (hwidth i).trans (mul_le_mul_of_nonneg_right hθ.1.le (sub_nonneg.mpr (hlu i).le))
    have h := Vu.StubbornCosineAverage.cosine_average_bound (hlu i) hc hf hv
    simpa only [mul_comm θ] using h
  have h := @independent_product_intermediate n (fun _ => ℝ) ℝ ms hp mx hx v q
    (fun _ z θ => |Real.cos (z*θ)|)
    (fun _ => by fun_prop) (fun _ _ _ => abs_nonneg _) (fun _ _ _ => Real.abs_cos_le_one _) hk
  change (∫ z : Fin n → ℝ,
    (∫ θ : ℝ, ∏ i, |Real.cos (z i*θ)| ∂uniformMeasure a b)^v
      ∂Measure.pi (fun i => uniformMeasure (l i) (u i))) ≤ q^n at h
  simp_rw [uniform_real_integral_eq_interval _ _ hab] at h
  exact h

#print axioms uniform_real_integral_eq_interval
#print axioms uniform_box_intermediate
end
end Vu.StubbornIntermediateBoxes
