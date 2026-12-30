import BourgadeHuang.RationalBulk.GaussianBetaSample
import scripts.DefectGaussianTentLimit
import Mathlib.Tactic

/-! Exact bridge from the upstream Gaussian-beta product and genuine empirical
point process to the dimension-uniform finite-density comparison. A vague
limit input is literally the source interface, not an intensity assumption. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang BourgadeHuang.RationalBulk
open scoped Topology BigOperators CompactlySupported
namespace Vu.DefectGaussianSampleTents
open Vu.DefectCountingTents Vu.DefectParticleTents Vu.DefectGaussianTentLimit

theorem sample_test (f : ℝ →C_c ℝ) (n : ℕ) (ω : GaussianBetaSpace) :
    test f (gaussianBetaState n ω).val.1=particleTest f (ω n) := by
  change clip (∫ y, f y ∂(gaussianBetaState n ω).val.1.measure) = _
  rw [gaussianBetaState_measure,integral_finset_sum_measure]
  · simp only [integral_dirac, particleTest]
  · intro i _;exact integrable_dirac

theorem centered_tests (β : ℝ) (hβ : 0<β) (ν : Measure LocalCountingMeasure)
    [IsFiniteMeasure ν] (h : VagueLawConverges (gaussianBetaProduct β hβ)
      (fun n ω=>(gaussianBetaState n ω).val.1) ν) :
    Tendsto (fun j=>∫ ξ,test (centered j) ξ ∂ν) atTop (𝓝 0) := by
  apply sine_tents_from_particle_limits β hβ ν
  · intro j
    have hj := h (test (centered j))
    simp only [sample_test] at hj
    simpa only [gaussianBetaProduct_integral β hβ _ _
      (particleTest_cont _).stronglyMeasurable] using hj
  · intro j
    have hj := h ((test (off j))^2)
    simp only [BoundedContinuousFunction.pow_apply, sample_test] at hj
    simpa only [gaussianBetaProduct_integral β hβ _ _
      ((particleTest_cont _).pow 2).stronglyMeasurable] using hj

#print axioms sample_test
#print axioms centered_tests
end Vu.DefectGaussianSampleTents
