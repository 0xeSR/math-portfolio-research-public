import scripts.DefectParticleTents
import Mathlib.Tactic

/-! This module bridges the graph and Gaussian particle *observable laws*;
there is no unproved or imported atomlessness, intensity, or Pfaffian input.
For upstream limit identities one only needs bounded continuous weak tests. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang BourgadeHuang.RationalBulk
open scoped Topology BigOperators CompactlySupported
namespace Vu.DefectGaussianTentLimit
open Vu.DefectCountingTents Vu.DefectParticleTents

theorem sine_tents_from_particle_limits (β : ℝ) (hβ : 0<β)
    (ν : Measure LocalCountingMeasure) [IsFiniteMeasure ν]
    (hc : ∀ j, Tendsto (fun n:ℕ=>∫ x, particleTest (centered j) x ∂gaussianBetaMeasure β (n+1))
      atTop (𝓝 (∫ ξ, test (centered j) ξ ∂ν)))
    (ho : ∀ j, Tendsto (fun n:ℕ=>∫ x, (particleTest (off j) x)^2 ∂gaussianBetaMeasure β (n+1))
      atTop (𝓝 (∫ ξ, (test (off j) ξ)^2 ∂ν))) :
    Tendsto (fun j=>∫ ξ, test (centered j) ξ ∂ν) atTop (𝓝 0) := by
  have hbound (j : ℕ) (a : ℝ) (ha : 0<a) :
      (∫ ξ,test (centered j) ξ ∂ν) ≤ a*Real.exp (β/2)+(1/(4*a))*(∫ ξ,(test (off j) ξ)^2 ∂ν) := by
    have hj := le_of_tendsto_of_tendsto' (hc j)
      (tendsto_const_nhds.add ((ho j).const_mul (1/(4*a))))
      (fun n=>actual_shift_comparison (N:=n+1) (by omega) hβ j a ha)
    apply hj.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply Real.exp_le_exp.mpr
    have hsq : (radius j)^2 ≤ 1 := by
      have h1 := radius_le_one j
      have h2 := radius_pos j
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+radius j by linarith)]
    linarith [mul_le_mul_of_nonneg_left hsq hβ.le]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let a : ℝ := ε/(4*Real.exp (β/2))
  have ha : 0<a := by dsimp [a]; positivity
  have hfirst : a*Real.exp (β/2)=ε/4 := by dsimp [a];field_simp;ring
  have ht := (off_test_sq_mean_lim ν).const_mul (1/(4*a))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))] with j hj
  have hpos : 0≤ ∫ ξ,test (centered j) ξ ∂ν :=
    integral_nonneg (fun ξ=>(clip_mem _).1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hpos]
  have h := hbound j a ha
  rw [hfirst] at h
  linarith

/-- A shrinking graph-particle floor transfers through those same bounded
continuous tents. No graph probability bound is assumed; pointwise
detection supplies it through the finite-particle comparison. -/
theorem graph_hit_test_tends_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ→ℕ)
    (x : (n:ℕ)→Ω→Fin (N n)→ℝ) (hx : ∀ n, Measurable (x n))
    (δ : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (C : ℕ→ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hweak : ∀ j, Tendsto (fun n=>∫ ω, particleTest (centered j) (x n ω) ∂μ)
      atTop (𝓝 (C j))) :
    Tendsto (fun n=>(μ {ω | ∃ i, |x n ω i|≤δ n}).toReal) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j,hj⟩ := (hC.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity))).exists
  have hweak' := (hweak j).eventually (gt_mem_nhds (show C j<ε/2 by linarith))
  have hr := radius_pos j
  filter_upwards [hweak',hδ.eventually (gt_mem_nhds (show (0:ℝ)<radius j/8 by positivity))] with n hn hd
  let A := {ω | ∃ i, |x n ω i|≤δ n}
  have hm : MeasurableSet A := by
    change MeasurableSet {ω | ∃ i, |x n ω i| ≤ δ n}
    simpa only [setOf_exists] using MeasurableSet.iUnion (fun i=>
      measurableSet_le (((measurable_pi_apply i).comp (hx n)).abs) measurable_const)
  have h01 : Integrable (fun ω=>particleTest (centered j) (x n ω)) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono'
      (((particleTest_cont _).measurable.comp (hx n)).aestronglyMeasurable)
    filter_upwards with ω
    change ‖clip _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (clip_mem _).1]
    exact (clip_mem _).2
  have hle := integral_mono
    ((integrable_const (μ:=μ) (1:ℝ)).indicator hm) (h01.const_mul 2)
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

#print axioms sine_tents_from_particle_limits
#print axioms graph_hit_test_tends_zero
end Vu.DefectGaussianTentLimit
