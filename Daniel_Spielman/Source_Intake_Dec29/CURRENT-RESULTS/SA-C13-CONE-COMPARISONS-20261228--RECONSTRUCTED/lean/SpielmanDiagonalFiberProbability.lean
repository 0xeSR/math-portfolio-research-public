import SpielmanGaussianModel
import SpielmanSmoothedCondition
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace DiagonalGap
open SmoothedGaussian

lemma scalar_diameter_measure (mu : ℝ) {v : ℝ≥0} (hv : v≠0) {S : Set ℝ} (D : ℝ)
    (hD : 0≤D) (hdiam : ∀ x∈S, ∀ y∈S, |x-y|≤D) :
    gaussianReal mu v S ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) * ENNReal.ofReal (2*D) := by
  by_cases he : S.Nonempty
  · obtain ⟨a,ha⟩ := he
    have hs : S ⊆ Set.Icc (a-D) (a+D) := by
      intro x hx
      have h := abs_le.mp (hdiam x hx a ha)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    refine (measure_mono hs).trans ?_
    have hh := SmoothedCondition.gaussian_interval_bound mu hv (a-D) (a+D)
    have heq : a+D-(a-D)=2*D := by ring
    rwa [heq] at hh
  · have hS : S=∅ := not_nonempty_iff_eq_empty.mp he
    simp [hS]

theorem coordinate_fiber_bound {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w : E ι) (hw : ‖w‖=1) (A : Set (E ι)) (hA : MeasurableSet A)
    (B : ℝ≥0∞)
    (hfiber : ∀ y : E ι, gaussianReal 0 v {t | y+t•w∈A} ≤ B) :
    isotropic v A ≤ B := by
  let μ := isotropic (ι:=ι) v
  let R := μ.map (SmoothedGaussian.residual w)
  let f : E ι → ℝ × E ι := fun x => (normalCoord w x,SmoothedGaussian.residual w x)
  let S : Set (ℝ × E ι) := {p | p.2+p.1•w∈A}
  have hf : Measurable f := (normal_measurable w).prodMk (residual_measurable w)
  have hS : MeasurableSet S :=
    hA.preimage (measurable_snd.add (measurable_fst.smul measurable_const))
  haveI : IsProbabilityMeasure R :=
    Measure.isProbabilityMeasure_map (residual_measurable w).aemeasurable
  have hpre : f ⁻¹' S=A := by
    ext x
    change SmoothedGaussian.residual w x+normalCoord w x•w∈A ↔ x∈A
    unfold SmoothedGaussian.residual
    rw [sub_add_cancel]
  change μ A ≤ B
  rw [← hpre,← Measure.map_apply hf hS,gaussian_coord_residual_product v w hw]
  change (gaussianReal 0 v).prod R S ≤ B
  rw [Measure.prod_apply_symm hS]
  calc
    _ ≤ ∫⁻ _y, B ∂R := lintegral_mono (fun y => hfiber y)
    _ = B := by simp

#print axioms scalar_diameter_measure
#print axioms coordinate_fiber_bound
end DiagonalGap
