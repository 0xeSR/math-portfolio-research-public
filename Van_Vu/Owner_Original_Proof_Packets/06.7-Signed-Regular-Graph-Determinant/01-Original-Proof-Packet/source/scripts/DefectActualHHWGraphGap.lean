import GeneralizedBulk.ProvedRegularGraphUniversality
import BourgadeHuang.RationalBulk.GaussianBetaLimit
import scripts.DefectGaussianSampleTents
import scripts.DefectVaryingGraphTentLimit

/-! Staged end-to-end test of the actual pinned source point-process
publication. This file is NOT independently verified until its own replay
receipt exists. It makes no new conjecture or signed fluctuation claim. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open scoped Topology BigOperators
namespace Vu.DefectActualHHWGraphGap
open Vu.DefectCountingTents Vu.DefectParticleTents Vu.DefectGaussianSampleTents
  Vu.DefectVaryingGraphTentLimit

theorem finite_test (f : CompactlySupportedContinuousMap ℝ ℝ) {M : ℕ} (x : Fin M→ℝ) :
    test f (finiteCountingConfiguration x)=particleTest f x := by
  change clip (∫ y,f y ∂(finiteCountingConfiguration x).measure) = _
  rw [finiteCountingConfiguration_measure,integral_finset_sum_measure]
  · simp only [integral_dirac,particleTest]
  · intro i _; exact integrable_dirac

theorem sine_tent_limit:
 Tendsto (fun j=>∫ ξ,test (centered j) ξ ∂sineOneLaw) atTop (𝓝 0):=by
 letI:IsProbabilityMeasure sineOneLaw:=by unfold sineOneLaw;infer_instance
 have h:=BourgadeHuang.RationalBulk.gaussianBeta_vague_full_convergence (1:ℚ) (by norm_num)
 simp only [Rat.cast_one] at h
 exact centered_tests 1 (by norm_num) sineOneLaw h
theorem vanishing_microscopic_floor (d : ℕ) (hd : 3≤d) (N : ℕ→ℕ) (hN : ∀ n,0<N n)
    (hlim : Tendsto N atTop atTop) [∀ n,Nonempty (RegularGraph (N n) d)]
    (E : ℝ) (hE : E^2<4*((d:ℝ)-1)) (δ : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n=>((regularGraphLaw (N n) d)
      {g | ∃ i, |(N n:ℝ)*(Real.pi*KestenMcKay.rawDensity d E)*
        (CanonicalSpectrum.graphValue g i-E)|≤δ n}).toReal) atTop (𝓝 0) := by
  letI (n:ℕ):IsProbabilityMeasure (regularGraphLaw (N n) d):=regularGraphLaw_isProbability _ _
  have hs:=sine_tent_limit
  apply varying_hit_test_tends_zero (fun n=>RegularGraph (N n) d)
    (fun n=>regularGraphLaw (N n) d) N
    (fun n g i=>(N n:ℝ)*(Real.pi*KestenMcKay.rawDensity d E)*(CanonicalSpectrum.graphValue g i-E))
    (fun n=>measurable_of_finite _) δ hδ _ hs
  intro j
  have hw := uniform_regular_graph_bulk_universality d hd N hN hlim E hE (test (centered j))
  have he (n : ℕ) :
      (∫ ξ,test (centered j) ξ ∂(regularGraphLaw (N n) d).map
        (uniformGraphPointProcess d (N n) E (Real.pi*KestenMcKay.rawDensity d E))) =
      ∫ g, particleTest (centered j) (fun i=>(N n:ℝ)*(Real.pi*KestenMcKay.rawDensity d E)*
        (CanonicalSpectrum.graphValue g i-E)) ∂regularGraphLaw (N n) d := by
    rw [integral_map (measurable_uniformGraphPointProcess _ _ _ _).aemeasurable
      (test (centered j)).continuous.aestronglyMeasurable]
    simp only [uniformGraphPointProcess,finite_test]
  simpa only [he] using hw

#print axioms vanishing_microscopic_floor
end Vu.DefectActualHHWGraphGap
