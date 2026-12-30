module

public import Vu.StubbornFarMoment
public import Vu.StubbornSincExpansion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Vu.PortSupport

@[expose] public section

/-! Instantiation of actual far signed moment to independent uniform
coefficient intervals, with exact agreement of normalized Lebesgue measure
and interval-integral sinc kernel. -/
namespace Vu.StubbornUniformBoxes
open MeasureTheory Finset
open scoped BigOperators ENNReal
noncomputable section

def uniformMeasure (l u : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(u-l)) • volume.restrict (Set.Ioc l u)

theorem uniformMeasure_univ (l u : ℝ) (hlu : l < u) :
    uniformMeasure l u Set.univ = 1 := by
  have hh : 0 < u-l := sub_pos.mpr hlu
  rw [uniformMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [div_mul_cancel₀ _ hh.ne']
  simp

theorem uniform_integral_eq_interval (l u : ℝ) (hlu : l < u) (f : ℝ → ℂ) :
    (∫ x, f x ∂uniformMeasure l u) =
      Vu.StubbornSincExpansion.uniformInterval l u f := by
  rw [uniformMeasure, integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr hlu.le)),
    ← intervalIntegral.integral_of_le hlu.le]
  unfold Vu.StubbornSincExpansion.uniformInterval
  rw [Algebra.smul_def]
  push_cast
  ring_nf
  exact mul_comm _ _

theorem uniform_box_far_moment {n k : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i < u i) (a b cutoff : ℝ) (hb : 0 < b) (hk : Even k) :
    (∫ z : Fin n → ℝ, ‖∫ θ : ℝ, Vu.StubbornFarMoment.phaseWeight a b cutoff θ *
        ∏ i, (Real.cos (z i * θ) : ℂ)‖^k
        ∂Measure.pi (fun i => uniformMeasure (l i) (u i))) ≤
      ∫ theta : Fin k → ℝ,
        (∏ j, ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖) *
          ∏ i, ‖Vu.StubbornSincExpansion.uniformInterval (l i) (u i)
            (fun x => ∏ j, (Real.cos (x*theta j) : ℂ))‖ := by
  let ms : (i : Fin n) → MeasureSpace ℝ := fun i => ⟨uniformMeasure (l i) (u i)⟩
  have hf : ∀ i, @IsFiniteMeasure ℝ (ms i).toMeasurableSpace
      (ms i).volume := by
    intro i
    change IsFiniteMeasure (uniformMeasure (l i) (u i))
    exact ⟨by rw [uniformMeasure_univ _ _ (hlu i)]; exact ENNReal.one_lt_top⟩
  have h := @Vu.StubbornFarMoment.actual_far_signed_moment_bound
    n k (fun _ => ℝ) ms hf a b cutoff hb hk (fun _ x => x)
      (fun _ => measurable_id)
  change (∫ z : Fin n → ℝ, ‖∫ θ : ℝ, Vu.StubbornFarMoment.phaseWeight a b cutoff θ *
      ∏ i, (Real.cos (z i * θ) : ℂ)‖^k
        ∂Measure.pi (fun i => uniformMeasure (l i) (u i))) ≤
      ∫ theta : Fin k → ℝ,
        (∏ j, ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖) *
          ∏ i, ‖∫ x : ℝ, ∏ j, (Real.cos (x * theta j) : ℂ)
            ∂uniformMeasure (l i) (u i)‖ at h
  simp_rw [uniform_integral_eq_interval _ _ (hlu _)] at h
  exact h

#print axioms uniformMeasure_univ
#print axioms uniform_integral_eq_interval
#print axioms uniform_box_far_moment
end
end Vu.StubbornUniformBoxes
