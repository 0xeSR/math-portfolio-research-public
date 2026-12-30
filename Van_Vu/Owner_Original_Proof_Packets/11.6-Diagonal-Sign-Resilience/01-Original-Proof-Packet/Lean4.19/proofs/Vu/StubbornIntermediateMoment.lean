import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Intermediate-frequency moment estimate from Jensen and independence.
Frequency is first normalized to a probability measure; multiply by the
interval volume to recover the unnormalized integral bound. -/
namespace Vu.StubbornIntermediateMoment
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem bounded_integrable {X : Type*} [MeasureSpace X]
    [IsFiniteMeasure (volume : Measure X)] (f : X → ℝ)
    (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable f := by
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  exact h1 x

theorem probability_power_jensen {X : Type*} [MeasureSpace X]
    [IsProbabilityMeasure (volume : Measure X)] (f : X → ℝ)
    (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (v : ℕ) :
    (∫ x, f x)^v ≤ ∫ x, (f x)^v := by
  have hi := bounded_integrable f hm h0 h1
  have hip := bounded_integrable (fun x => (f x)^v) (hm.pow_const _)
    (fun x => pow_nonneg (h0 x) _) (fun x => pow_le_one₀ (h0 x) (h1 x))
  exact (convexOn_pow v).map_integral_le
    ((continuous_pow v).continuousOn) isClosed_Ici
    (Filter.Eventually.of_forall h0) hi hip

theorem intermediate_normalized_bound {X Z : Type*}
    [MeasureSpace X] [MeasureSpace Z]
    [IsProbabilityMeasure (volume : Measure X)]
    [IsProbabilityMeasure (volume : Measure Z)]
    (F : Z → X → ℝ) (hm : Measurable (Function.uncurry F))
    (h0 : ∀ z x, 0 ≤ F z x) (h1 : ∀ z x, F z x ≤ 1)
    (v : ℕ) (C : ℝ) (hC : ∀ᵐ x ∂(volume : Measure X), (∫ z, (F z x)^v) ≤ C) :
    (∫ z, (∫ x, F z x)^v) ≤ C := by
  have hmz (z : Z) : Measurable (F z) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hpow : Measurable (fun p : Z × X => (F p.1 p.2)^v) := hm.pow_const _
  have hI : Integrable (fun p : Z × X => (F p.1 p.2)^v) :=
    bounded_integrable _ hpow (fun p => pow_nonneg (h0 p.1 p.2) _)
      (fun p => pow_le_one₀ (h0 p.1 p.2) (h1 p.1 p.2))
  have hFi : Integrable (Function.uncurry F) := bounded_integrable _ hm
    (fun p => h0 p.1 p.2) (fun p => h1 p.1 p.2)
  have hinner0 (z : Z) : 0 ≤ ∫ x, F z x := integral_nonneg (h0 z)
  have hinner1 (z : Z) : (∫ x, F z x) ≤ 1 := by
    have h := integral_mono (bounded_integrable (F z) (hmz z) (h0 z) (h1 z))
      (integrable_const 1) (h1 z)
    simpa using h
  have hleft : Integrable (fun z => (∫ x, F z x)^v) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (continuous_pow v).comp_aestronglyMeasurable hFi.integral_prod_left.aestronglyMeasurable
    · filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hinner0 z) _)]
      exact pow_le_one₀ (hinner0 z) (hinner1 z)
  calc
    _ ≤ ∫ z, ∫ x, (F z x)^v :=
      integral_mono hleft hI.integral_prod_left
        (fun z => probability_power_jensen (F z) (hmz z) (h0 z) (h1 z) v)
    _ = ∫ x, ∫ z, (F z x)^v := by
      apply integral_integral_swap
      simpa only [Function.uncurry_apply_pair, Measure.volume_eq_prod] using hI
    _ ≤ ∫ _x : X, C := integral_mono_ae hI.integral_prod_right (integrable_const _) hC
    _ = C := by simp


theorem independent_product_intermediate {n : ℕ} {E : Fin n → Type*} {X : Type*}
    [∀ i, MeasureSpace (E i)] [∀ i, IsProbabilityMeasure (volume : Measure (E i))]
    [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)]
    (v : ℕ) (q : ℝ)
    (g : (i : Fin n) → E i → X → ℝ)
    (hgm : ∀ i, Measurable (Function.uncurry (g i)))
    (hg0 : ∀ i z x, 0 ≤ g i z x) (hg1 : ∀ i z x, g i z x ≤ 1)
    (hK : ∀ᵐ x ∂(volume : Measure X), ∀ i, (∫ z : E i, (g i z x)^v) ≤ q) :
    (∫ z : (i : Fin n) → E i, (∫ x : X, ∏ i, g i (z i) x)^v) ≤ q^n := by
  let F := fun (z : (i : Fin n) → E i) (x : X) => ∏ i, g i (z i) x
  have hm : Measurable (Function.uncurry F) := by
    apply Finset.measurable_prod
    intro i _
    exact (hgm i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  have h0 : ∀ z x, 0 ≤ F z x := fun z x => prod_nonneg (fun i _ => hg0 i (z i) x)
  have h1 : ∀ z x, F z x ≤ 1 := fun z x =>
    prod_le_one (fun i _ => hg0 i (z i) x) (fun i _ => hg1 i (z i) x)
  have hC : ∀ᵐ x ∂(volume : Measure X), (∫ z : (i : Fin n) → E i, (F z x)^v) ≤ q^n := by
    filter_upwards [hK] with x hx
    calc
      _ = ∫ z : (i : Fin n) → E i, ∏ i, (g i (z i) x)^v := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact (prod_pow univ v (fun i => g i (z i) x)).symm
      _ = ∏ i, ∫ z : E i, (g i z x)^v :=
        integral_fintype_prod_eq_prod (Fin n) (fun i (z : E i) => (g i z x)^v)
      _ ≤ ∏ _i : Fin n, q :=
        prod_le_prod (fun i _ => integral_nonneg (fun z => pow_nonneg (hg0 i z x) _))
          (fun i _ => hx i)
      _ = _ := by simp
  exact intermediate_normalized_bound F hm h0 h1 v (q^n) hC

#print axioms independent_product_intermediate

#print axioms bounded_integrable
#print axioms probability_power_jensen
#print axioms intermediate_normalized_bound
end
end Vu.StubbornIntermediateMoment
