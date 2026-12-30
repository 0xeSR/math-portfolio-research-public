import scripts.DefectGaussianTentLimit
noncomputable section
open MeasureTheory Filter Set BourgadeHuang
open scoped Topology BigOperators
namespace Vu.DefectVaryingGraphTentLimit
open Vu.DefectCountingTents Vu.DefectParticleTents

theorem varying_hit_test_tends_zero (Ω : ℕ→Type*) [∀ n,MeasurableSpace (Ω n)]
    (μ : (n:ℕ)→Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)] (N : ℕ→ℕ)
    (x : (n:ℕ)→Ω n→Fin (N n)→ℝ) (hx : ∀ n, Measurable (x n))
    (δ : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (C : ℕ→ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hweak : ∀ j, Tendsto (fun n=>∫ ω, particleTest (centered j) (x n ω) ∂(μ n))
      atTop (𝓝 (C j))) :
    Tendsto (fun n=>(μ n {ω | ∃ i, |x n ω i|≤δ n}).toReal) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j,hj⟩ := (hC.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity))).exists
  have hweak' := (hweak j).eventually (gt_mem_nhds (show C j<ε/2 by linarith))
  have hr := radius_pos j
  filter_upwards [hweak',hδ.eventually (gt_mem_nhds (show (0:ℝ)<radius j/8 by positivity))] with n hn hd
  let A : Set (Ω n) := {ω | ∃ i, |x n ω i|≤δ n}
  have hm : MeasurableSet A := by
    change MeasurableSet {ω : Ω n | ∃ i, |x n ω i| ≤ δ n}
    simpa only [setOf_exists] using MeasurableSet.iUnion (fun i=>
      measurableSet_le (((measurable_pi_apply i).comp (hx n)).abs) measurable_const)
  have h01 : Integrable (fun ω=>particleTest (centered j) (x n ω)) (μ n) := by
    apply (integrable_const (μ:=μ n) (1:ℝ)).mono'
      (((particleTest_cont _).measurable.comp (hx n)).aestronglyMeasurable)
    filter_upwards with ω
    change ‖clip _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (clip_mem _).1]
    exact (clip_mem _).2
  have hle := integral_mono
    ((integrable_const (μ:=μ n) (1:ℝ)).indicator hm) (h01.const_mul 2)
    (f:=A.indicator (fun _=>(1:ℝ))) (g:=fun ω=>2*particleTest (centered j) (x n ω))
    (fun ω=>by
      by_cases hω : ω∈A
      · obtain ⟨i,hi⟩ := hω
        rw [indicator_of_mem (show ω∈A from ⟨i,hi⟩)]
        change 1 ≤ 2 * particleTest (centered j) (x n ω)
        linarith [detect_particle (x n ω) i j (hi.trans hd.le)]
      · rw [indicator_of_not_mem hω]
        exact mul_nonneg (by norm_num) (clip_mem _).1)
  rw [integral_indicator hm,setIntegral_const,integral_const_mul] at hle
  simp only [smul_eq_mul,mul_one,measureReal_def] at hle
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  exact hle.trans_lt (by linarith)

#print axioms varying_hit_test_tends_zero
end Vu.DefectVaryingGraphTentLimit
