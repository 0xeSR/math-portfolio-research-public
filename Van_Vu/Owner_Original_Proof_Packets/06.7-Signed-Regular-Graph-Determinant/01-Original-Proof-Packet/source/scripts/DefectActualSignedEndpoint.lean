import scripts.DefectSignedConditionalLaw
import scripts.DefectUniformGraphEndpoint
import Mathlib.Tactic

/-! Literal signed determinant endpoint on actual varying finite uniform
regular graphs. It only assumes the ordinary characteristic limit,
the sign-weighted zero limit, and vanishing singular probability.
Those graph-specific stochastic limits are not supplied by this file. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical
namespace Vu.DefectActualSignedEndpoint
open Vu.DefectUniformGraphEndpoint
open Vu.DefectSignedCharacteristicSplit Vu.DefectSignedConditionalLaw

def positive (N d : ℕ) : Set (RegularGraph N d) := {g|0<detReal g}
def negative (N d : ℕ) : Set (RegularGraph N d) := {g|detReal g<0}

theorem actual_signed_endpoint
    (N : ℕ→ℕ) (d : ℕ) [∀ n,Nonempty (RegularGraph (N n) d)]
    (hu : ∀ u : ℝ,Tendsto (fun n=>∫ g,phase u (realNormalized (N n) d g) ∂regularGraphLaw (N n) d)
      atTop (𝓝 (Real.exp (-(u^2)/2):ℂ)))
    (hs : ∀ u : ℝ,Tendsto (fun n=>∫ g,(signMark (detReal g):ℂ)*phase u (realNormalized (N n) d g)
       ∂regularGraphLaw (N n) d) atTop (𝓝 0))
    (hz : Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|detReal g=0}) atTop (𝓝 0)) :
    Tendsto (fun n=>(regularGraphLaw (N n) d).real (positive (N n) d)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n=>(regularGraphLaw (N n) d).real (negative (N n) d)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n=>conditionalLaw (regularGraphLaw (N n) d) (positive (N n) d)
      (realNormalized (N n) d) (measurable_of_finite _)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
    Tendsto (fun n=>conditionalLaw (regularGraphLaw (N n) d) (negative (N n) d)
      (realNormalized (N n) d) (measurable_of_finite _)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) := by
  have hc := fun u=>signed_subchar_limit_varying (fun n=>RegularGraph (N n) d)
    (fun n=>regularGraphLaw (N n) d) (fun _ g=>detReal g) (fun n=>realNormalized (N n) d)
    (fun _=>measurable_of_finite _) (fun _=>measurable_of_finite _) u
    (Real.exp (-(u^2)/2):ℂ) (hu u) (hs u) hz
  have hpos : Tendsto (fun n=>∫ g,(positive (N n) d).indicator
      (fun w=>phase 0 (realNormalized (N n) d w)) g ∂regularGraphLaw (N n) d)
      atTop (𝓝 (1/2:ℂ)) := by simpa [positive,Set.indicator] using (hc 0).1
  have hneg : Tendsto (fun n=>∫ g,(negative (N n) d).indicator
      (fun w=>phase 0 (realNormalized (N n) d w)) g ∂regularGraphLaw (N n) d)
      atTop (𝓝 (1/2:ℂ)) := by simpa [negative,Set.indicator] using (hc 0).2
  have hmpos : ∀ n,MeasurableSet (positive (N n) d) := fun n=>(Set.toFinite _).measurableSet
  have hmneg : ∀ n,MeasurableSet (negative (N n) d) := fun n=>(Set.toFinite _).measurableSet
  have hepos (n : ℕ) :
      (∫ g,(positive (N n) d).indicator
       (fun w=>phase 0 (realNormalized (N n) d w)) g ∂regularGraphLaw (N n) d) =
      ((regularGraphLaw (N n) d).real (positive (N n) d):ℂ) := by
    simp [phase,integral_indicator_const,hmpos,smul_eq_mul]
  have heneg (n : ℕ) :
      (∫ g,(negative (N n) d).indicator
       (fun w=>phase 0 (realNormalized (N n) d w)) g ∂regularGraphLaw (N n) d) =
      ((regularGraphLaw (N n) d).real (negative (N n) d):ℂ) := by
    simp [phase,integral_indicator_const,hmneg,smul_eq_mul]
  simp_rw [hepos] at hpos
  simp_rw [heneg] at hneg
  have hp : Tendsto (fun n=>(regularGraphLaw (N n) d).real (positive (N n) d)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (Complex.continuous_re.tendsto (1/2:ℂ)).comp hpos
  have hn : Tendsto (fun n=>(regularGraphLaw (N n) d).real (negative (N n) d)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (Complex.continuous_re.tendsto (1/2:ℂ)).comp hneg
  refine ⟨hp,hn,?_,?_⟩
  · apply conditional_weak_gaussian (fun n=>RegularGraph (N n) d) (fun n=>regularGraphLaw (N n) d)
      (fun n=>positive (N n) d) hmpos (fun n=>realNormalized (N n) d)
      (fun _=>measurable_of_finite _) hp
    intro u
    simpa [positive,Set.indicator] using (hc u).1
  · apply conditional_weak_gaussian (fun n=>RegularGraph (N n) d) (fun n=>regularGraphLaw (N n) d)
      (fun n=>negative (N n) d) hmneg (fun n=>realNormalized (N n) d)
      (fun _=>measurable_of_finite _) hn
    intro u
    simpa [negative,Set.indicator] using (hc u).2
#print axioms actual_signed_endpoint
end Vu.DefectActualSignedEndpoint
