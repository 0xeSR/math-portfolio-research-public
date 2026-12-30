import SpielmanGaussianModel
import SpielmanSmoothedCondition
open MeasureTheory ProbabilityTheory Set SmoothedGaussian
open scoped NNReal ENNReal
namespace BiconicSmoothed
variable {ι : Type*} [Fintype ι]

/-- Gaussian measure of an arbitrary measurable tube whose intersections
with each line parallel to a unit vector have uniformly bounded diameter.
No choice of a measurable center on the line is required. -/
theorem gaussian_line_diameter (v : ℝ≥0) (hv : v≠0)
    (w a : E ι) (hw : ‖w‖=1) (S : Set (E ι)) (hS : MeasurableSet S)
    (L : ℝ) (hL : 0≤L)
    (hdiam : ∀ (b : E ι) (s t : ℝ), s≤t → b+s • w∈S → b+t • w∈S → t-s≤L) :
    isotropic v {g : E ι | a+g∈S} ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*L) := by
  let μ := isotropic (ι:=ι) v
  let ν := μ.map (residual w)
  let f : E ι→ℝ×E ι := fun g=>(normalCoord w g,residual w g)
  let F : ℝ×E ι→E ι := fun p=>a+p.2+p.1 • w
  have hf : Measurable f := (normal_measurable w).prodMk (residual_measurable w)
  have hF : Measurable F := by fun_prop
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (residual_measurable w).aemeasurable
  have hcomp (g : E ι) : F (f g)=a+g := by
    dsimp [F,f,SmoothedGaussian.residual]
    abel
  have he : {g : E ι | a+g∈S}=f ⁻¹' (F ⁻¹' S) := by ext g; simp [hcomp]
  rw [he,←Measure.map_apply hf (hF hS)]
  change μ.map f _≤_
  rw [show μ.map f=(gaussianReal 0 v).prod ν from gaussian_coord_residual_product v w hw,
    Measure.prod_apply_symm (hF hS)]
  calc
    _ ≤ ∫⁻ _b : E ι, ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*L) ∂ν := by
      apply lintegral_mono
      intro b
      let T : Set ℝ := {s | a+b+s • w∈S}
      change gaussianReal 0 v T≤_
      by_cases hT : T.Nonempty
      · obtain ⟨s,hs⟩ := hT
        have hsub : T⊆Icc (s-L) (s+L) := by
          intro t ht
          rcases le_total s t with h | h
          · have hd := hdiam (a+b) s t h hs ht
            exact ⟨by linarith,by linarith⟩
          · have hd := hdiam (a+b) t s h ht hs
            exact ⟨by linarith,by linarith⟩
        apply (measure_mono hsub).trans
        have hb := SmoothedCondition.gaussian_interval_bound 0 hv (s-L) (s+L)
        simpa only [show s+L-(s-L)=2*L by ring] using hb
      · rw [Set.not_nonempty_iff_eq_empty.mp hT,measure_empty]
        exact bot_le
    _ = _ := by simp

#print axioms gaussian_line_diameter
end BiconicSmoothed
