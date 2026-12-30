import GeneralizedBulk.Graph.UniformSwitching
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Vu.DefectFiniteMajority

theorem majority_of_uniform_map {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω→A) (hF : Measurable F)
    (hmap : Measure.map F P = GeneralizedBulk.Graph.finiteUniform A)
    (s : Finset A) (good : Set Ω) (hg : MeasurableSet good)
    (hfail : P goodᶜ ≤ ENNReal.ofReal (1/2:ℝ))
    (hgood : ∀ ω∈good,F ω∈s) :
    (Fintype.card A:ℝ)≤2*(s.card:ℝ) := by
  have hsub : good⊆F ⁻¹' (s:Set A) := hgood
  have hf : P.real goodᶜ ≤ 1/2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail
    simpa [measureReal_def] using hh
  have hsum := measureReal_add_measureReal_compl (μ:=P) hg
  rw [measureReal_univ_eq_one] at hsum
  have hhalf : 1/2≤P.real good := by linarith
  have hmeas : MeasurableSet (s : Set A) := s.finite_toSet.measurableSet
  have hhalf' : 1/2≤P.real (F ⁻¹' (s:Set A)) := hhalf.trans (measureReal_mono hsub)
  have hμ : P.real (F ⁻¹' (s:Set A)) = (s.card:ℝ)/(Fintype.card A:ℝ) := by
    rw [measureReal_def,←Measure.map_apply hF hmeas,hmap]
    exact GeneralizedBulk.Graph.finiteUniform_finset_toReal s
  rw [hμ] at hhalf'
  have hcard : 0<(Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  linarith [(le_div_iff₀ hcard).1 hhalf']
#print axioms majority_of_uniform_map
end Vu.DefectFiniteMajority
