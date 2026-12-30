import SpielmanGaussianTubeFubini
open Set MeasureTheory ProbabilityTheory SmoothedGaussian
open scoped NNReal ENNReal
namespace LPLine
noncomputable section
variable {K : Type*} [Fintype K]
def coordinateGaussian (v : ℝ≥0) (a : K → ℝ) : Measure (K → ℝ) :=
  (Measure.pi (fun _ : K => gaussianReal 0 v)).map (fun g => a+g)
instance (v : ℝ≥0) (a : K → ℝ) : IsProbabilityMeasure (coordinateGaussian v a) :=
  Measure.isProbabilityMeasure_map (show Measurable (fun g : K→ℝ => a+g) by fun_prop).aemeasurable

def densityCap (v : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)

/-- Actual translated iid-coordinate Gaussian law, for a raw direction (including zero). -/
theorem rawTube (v : ℝ≥0) (hv : v≠0) (a w : K→ℝ) (S : Set (K→ℝ))
    (hS : MeasurableSet S) (D L : ℝ) (hL : 0≤L)
    (hprod : D*‖WithLp.toLp 2 w‖≤L)
    (hf : ∀ (b : K→ℝ) (s t : ℝ), s≤t → b+s•w∈S → b+t•w∈S → t-s≤D) :
    coordinateGaussian v a S ≤ densityCap v * ENNReal.ofReal (2*L) := by
  by_cases h0 : w=0
  · subst w
    have he : S=∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      intro b hb
      obtain ⟨t,ht⟩ := exists_gt (max D 0)
      have ht0 : 0≤t := (le_max_right _ _).trans ht.le
      have hh := hf b 0 t ht0 (by simpa using hb) (by simpa using hb)
      linarith [lt_of_le_of_lt (le_max_left D 0) ht])
    simp [he]
  let u : E K := WithLp.toLp 2 w
  have hu : 0<‖u‖ := norm_pos_iff.mpr (fun h => h0 (congrArg WithLp.ofLp h))
  let z : E K := ‖u‖⁻¹ • u
  have hz : ‖z‖=1 := by simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos hu,hu.ne']
  let T : Set (E K) := WithLp.ofLp ⁻¹' S
  have hT : MeasurableSet T := (MeasurableEquiv.toLp 2 (K→ℝ)).symm.measurable hS
  have htube := BiconicSmoothed.gaussian_line_diameter v hv z (WithLp.toLp 2 a) hz T hT L hL (by
    intro b s t hst hs ht
    have h1 (q : ℝ) : WithLp.ofLp (b+q•z) = WithLp.ofLp b+(q/‖u‖)•w := by
      simp [z,u,div_eq_mul_inv,smul_smul]
    have hs' : WithLp.ofLp b+(s/‖u‖)•w∈S := by rw [←h1]; exact hs
    have ht' : WithLp.ofLp b+(t/‖u‖)•w∈S := by rw [←h1]; exact ht
    have h := hf (WithLp.ofLp b) _ _ (div_le_div_of_nonneg_right hst hu.le) hs' ht'
    rw [←sub_div,div_le_iff₀ hu] at h
    exact h.trans hprod)
  unfold coordinateGaussian
  rw [Measure.map_apply (by fun_prop) hS]
  unfold isotropic at htube
  rw [Measure.map_apply (show Measurable (WithLp.toLp 2 : (K→ℝ) → E K) from (MeasurableEquiv.toLp 2 (K→ℝ)).measurable)
    (show MeasurableSet {g : E K | WithLp.toLp 2 a+g∈T} from (show Measurable (fun g : E K =>WithLp.toLp 2 a+g) by fun_prop) hT)] at htube
  exact htube
#print axioms rawTube
end
end LPLine
