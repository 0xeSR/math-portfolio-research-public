import Vu.DefectSignedCharacteristicSplit
import scripts.DefectLevyBridge
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-! Actual conditional law on each of the positive and negative sign
events. If a finite exceptional initial sign event has zero mass, choose
the standard Gaussian solely to make a total sequence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace Vu.DefectSignedConditionalLaw
open Vu.DefectSignedCharacteristicSplit

def conditionalLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω)
    (X : Ω→ℝ) (hX : Measurable X) : ProbabilityMeasure ℝ :=
  if h : P s=0 then Vu.DefectLevyBridge.standardNormal else
    letI : IsProbabilityMeasure (cond P s) := cond_isProbabilityMeasure h
    ProbabilityMeasure.map (⟨cond P s,inferInstance⟩ : ProbabilityMeasure Ω) hX.aemeasurable

theorem conditional_char {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) (hs : MeasurableSet s)
    (hP : P s≠0) (X : Ω→ℝ) (hX : Measurable X) (u : ℝ) :
    charFun (conditionalLaw P s X hX : Measure ℝ) u =
      (∫ ω,s.indicator (fun w=>phase u (X w)) ω ∂P)/(P.real s:ℂ) := by
  unfold conditionalLaw
  rw [dif_neg hP,Vu.DefectLevyBridge.char_eq_phase_integral]
  change (∫ x,Vu.DefectLevyBridge.phase u x ∂Measure.map X (cond P s))=_
  rw [integral_map hX.aemeasurable (by unfold Vu.DefectLevyBridge.phase;fun_prop :
    Continuous (Vu.DefectLevyBridge.phase u)).aestronglyMeasurable]
  change (∫ ω,phase u (X ω) ∂cond P s)=_
  rw [ProbabilityTheory.cond,integral_smul_measure,←integral_indicator hs]
  simp [measureReal_def,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Positive/negative/event-conditioned standard-normal limit, when the
unnormalized conditional characteristic converges to half Gaussian and
event mass converges to one half. Works on genuinely varying finite
graph sample spaces. -/
theorem conditional_weak_gaussian
    (Ω : ℕ→Type*) [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (s : ∀ n,Set (Ω n)) (hs : ∀ n,MeasurableSet (s n))
    (X : ∀ n,Ω n→ℝ) (hX : ∀ n,Measurable (X n))
    (hmass : Tendsto (fun n=>(P n).real (s n)) atTop (𝓝 (1/2:ℝ)))
    (hchar : ∀ u : ℝ,Tendsto (fun n=>∫ ω,(s n).indicator (fun w=>phase u (X n w)) ω ∂P n)
      atTop (𝓝 ((Real.exp (-(u^2)/2):ℂ)/2))) :
    Tendsto (fun n=>conditionalLaw (P n) (s n) (X n) (hX n)) atTop
      (𝓝 Vu.DefectLevyBridge.standardNormal) := by
  apply Vu.DefectLevyBridge.weak_of_standard_normal_char
  intro u
  have hmassC : Tendsto (fun n=>((P n).real (s n):ℂ)) atTop (𝓝 (1/2:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1/2:ℝ)).comp hmass
  have hQ := (hchar u).div hmassC (by norm_num : (1/2:ℂ)≠0)
  have he : ∀ᶠ n in atTop,(P n) (s n)≠0 := by
    filter_upwards [hmass.eventually_const_lt (by norm_num : (0:ℝ)<1/2)] with n hn
    intro hz
    simp [measureReal_def,hz] at hn
  have hconv := hQ.congr' (he.mono fun n hn=>(conditional_char (P n) (s n) (hs n) hn (X n) (hX n) u).symm)
  convert hconv using 1
  field_simp
#print axioms conditional_char
#print axioms conditional_weak_gaussian
end Vu.DefectSignedConditionalLaw
