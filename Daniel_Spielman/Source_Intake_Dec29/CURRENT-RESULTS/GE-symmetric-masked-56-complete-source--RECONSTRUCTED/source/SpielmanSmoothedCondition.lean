import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
open scoped ENNReal NNReal Real

open MeasureTheory ProbabilityTheory
namespace SmoothedCondition

/-! Preliminary components for survey Conjecture 17; not a completed condition-number proof. -/

lemma scalar_gaussian_pdf_bound (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  unfold gaussianPDFReal
  have he : Real.exp (-(x-μ)^2/(2*(v:ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  simpa using mul_le_mul_of_nonneg_left he (show 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ by positivity)

theorem gaussian_interval_bound (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a b : ℝ) :
    gaussianReal μ v (Set.Icc a b) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) * ENNReal.ofReal (b-a) := by
  rw [gaussianReal_apply _ hv]
  calc
    _ ≤ ∫⁻ x in Set.Icc a b, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (scalar_gaussian_pdf_bound μ v x))
    _ = _ := by simp [lintegral_const, Real.volume_Icc]

theorem deterministic_threshold {K z T : ℝ}
    (hz : 0 < |z|) (hT : 2 ≤ T)
    (h : T ≤ (K+|z|)/|z|) : |z| ≤ 2*K/T := by
  have hTp : 0<T := by linarith
  have h1 := (le_div_iff₀ hz).mp h
  apply (le_div_iff₀ hTp).mpr
  nlinarith [mul_nonneg (show 0 ≤ T-2 by linarith) (abs_nonneg z)]

theorem gaussian_threshold_bound (μ K T : ℝ) (hK : 0≤K) (hT : 2≤T) {v : ℝ≥0}
    (hv : v ≠ 0) :
    gaussianReal μ v {z | 0 < |z| ∧ T ≤ (K+|z|)/|z|} ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) * ENNReal.ofReal (4*K/T) := by
  calc
    _ ≤ gaussianReal μ v (Set.Icc (-(2*K/T)) (2*K/T)) := by
      apply measure_mono
      intro z hz
      exact abs_le.mp (deterministic_threshold hz.1 hT hz.2)
    _ ≤ _ := by
      have hb := gaussian_interval_bound μ hv (-(2*K/T)) (2*K/T)
      have heq : 2*K/T - -(2*K/T) = 4*K/T := by ring
      rwa [heq] at hb

#print axioms gaussian_interval_bound
#print axioms deterministic_threshold
#print axioms gaussian_threshold_bound

/-- Fubini step for a Gaussian scalar with a shift and threshold depending measurably
on all remaining randomness. -/
theorem product_shifted_interval {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (m K : Ω → ℝ)
    (hm : Measurable m) (hK : Measurable K) {v : ℝ≥0} (hv : v≠0) :
    (ν.prod (gaussianReal 0 v)) {p : Ω × ℝ | |p.2+m p.1| ≤ K p.1} ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) *
        ∫⁻ ω, ENNReal.ofReal (2*K ω) ∂ν := by
  have hset : MeasurableSet {p : Ω × ℝ | |p.2+m p.1| ≤ K p.1} :=
    measurableSet_le ((measurable_snd.add (hm.comp measurable_fst)).abs)
      (hK.comp measurable_fst)
  rw [Measure.prod_apply hset]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) *
      ENNReal.ofReal (2*K ω) ∂ν := by
      apply lintegral_mono
      intro ω
      have he : Prod.mk ω ⁻¹' {p : Ω × ℝ | |p.2+m p.1| ≤ K p.1} =
        (fun z : ℝ => z + m ω) ⁻¹' Set.Icc (-K ω) (K ω) := by
        ext z
        change |z + m ω| ≤ K ω ↔ -K ω ≤ z + m ω ∧ z + m ω ≤ K ω
        exact abs_le
      change (gaussianReal 0 v) (Prod.mk ω ⁻¹' {p : Ω × ℝ | |p.2+m p.1| ≤ K p.1}) ≤ _
      rw [he, ← Measure.map_apply (by fun_prop) measurableSet_Icc,
        gaussianReal_map_add_const, zero_add]
      have hh := gaussian_interval_bound (m ω) hv (-K ω) (K ω)
      simpa only [sub_neg_eq_add,two_mul] using hh
    _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]
#print axioms product_shifted_interval
end SmoothedCondition
