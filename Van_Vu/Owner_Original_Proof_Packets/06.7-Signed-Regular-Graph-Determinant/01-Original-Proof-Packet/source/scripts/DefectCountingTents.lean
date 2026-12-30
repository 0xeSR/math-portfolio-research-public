import BourgadeHuang.FactorialConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
noncomputable section
open MeasureTheory Filter Set BourgadeHuang
open scoped Topology CompactlySupported BoundedContinuousFunction
namespace Vu.DefectCountingTents

def tent (c w x : ℝ) := max 0 (1-|x-c|/w)

theorem tent_mem (c w x : ℝ) (hw : 0<w) : tent c w x ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  have := div_nonneg (abs_nonneg (x-c)) hw.le
  linarith

theorem tent_zero (c w x : ℝ) (hw : 0<w) (hx : w ≤ |x-c|) : tent c w x = 0 := by
  unfold tent
  apply max_eq_left
  have := (le_div_iff₀ hw).mpr (show 1*w ≤ |x-c| by simpa using hx)
  linarith

def compactTent (c w : ℝ) (hw : 0<w) : ℝ →C_c ℝ :=
  ⟨⟨tent c w, by unfold tent; fun_prop⟩,
    HasCompactSupport.intro' (show IsCompact (Icc (c-w) (c+w)) from isCompact_Icc) isClosed_Icc (fun x hx => by
      classical
      apply tent_zero c w x hw
      by_contra H
      have hz := abs_lt.mp (lt_of_not_ge H)
      exact hx ⟨by linarith [hz.1], by linarith [hz.2]⟩)⟩

def radius (j : ℕ) : ℝ := 1/((j:ℝ)+1)
theorem radius_pos (j : ℕ) : 0<radius j := by unfold radius;positivity
theorem radius_le_one (j : ℕ) : radius j≤1 := by
  unfold radius
  apply (div_le_iff₀ (by positivity : (0:ℝ)<j+1)).2
  simp
theorem radius_lim : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def off (j : ℕ) := compactTent (radius j) (radius j/4) (by have := radius_pos j;positivity)

theorem off_zero_outside (j : ℕ) (x : ℝ) (hx : x ∉ Icc (0:ℝ) 2) : off j x=0 := by
  have hr := radius_pos j
  have hr' := radius_le_one j
  apply tent_zero _ _ _ (by positivity)
  by_contra hn
  have hz := abs_lt.mp (lt_of_not_ge hn)
  exact hx ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem off_eventually_zero (x : ℝ) : ∀ᶠ j in atTop, off j x=0 := by
  by_cases hx : 0<x
  · filter_upwards [radius_lim.eventually (gt_mem_nhds (show 0<x/2 by positivity))] with j hj
    have hr := radius_pos j
    apply tent_zero _ _ _ (by positivity)
    exact (by linarith : radius j/4 ≤ x-radius j).trans (le_abs_self _)
  · filter_upwards with j
    have hr := radius_pos j
    apply tent_zero _ _ _ (by positivity)
    exact (by linarith : radius j/4 ≤ -(x-radius j)).trans (neg_le_abs _)

/-- A single compact envelope suffices for every configuration, even with
unbounded particle count and without a finite first moment of that count. -/
theorem off_integral_lim (ξ : LocalCountingMeasure) :
    Tendsto (fun j => ∫ x, off j x ∂ξ.measure) atTop (𝓝 0) := by
  let K := Icc (0:ℝ) 2
  let B := K.indicator (fun _ : ℝ => (1:ℝ))
  have hb : Integrable B ξ.measure :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const.mpr
      (Or.inr isCompact_Icc.measure_lt_top))
  have h := tendsto_integral_of_dominated_convergence (μ:=ξ.measure)
    (F:=fun j x=>off j x) (f:=fun _=>0) B (fun j=>(off j).continuous.aestronglyMeasurable) hb
    (fun j=> by
      filter_upwards with x
      by_cases hx : x∈K
      · simp only [B,indicator_of_mem hx, Real.norm_eq_abs]
        have hh := tent_mem (radius j) (radius j/4) x (by have := radius_pos j;positivity)
        exact (abs_of_nonneg hh.1).le.trans hh.2
      · simp [B,hx,off_zero_outside j x hx])
    (by
      filter_upwards with x
      exact tendsto_const_nhds.congr' ((off_eventually_zero x).mono (fun j hj=>hj.symm)))
  simpa using h

def clip (t : ℝ) := max 0 (min 1 t)
theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

/-- This is a genuine bounded continuous vague-topology test. -/
def test (f : ℝ →C_c ℝ) : LocalCountingMeasure →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ=>clip (∫ x, f x ∂ξ.measure))
    ((show Continuous clip by unfold clip;fun_prop).comp (continuous_linearStatistic f))
    1 (fun ξ=>by rw [Real.norm_eq_abs,abs_of_nonneg (clip_mem _).1]; exact (clip_mem _).2)

theorem off_test_sq_mean_lim (ν : Measure LocalCountingMeasure) [IsFiniteMeasure ν] :
    Tendsto (fun j=>∫ ξ, (test (off j) ξ)^2 ∂ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=ν)
    (F:=fun j ξ=>(test (off j) ξ)^2) (f:=fun _=>0) (fun _=>1)
    (fun j=>((test (off j)).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
    (fun j=>by
      filter_upwards with ξ
      have hm : test (off j) ξ ∈ Icc (0:ℝ) 1 := clip_mem _
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg hm.1 (show 0 ≤ 1-test (off j) ξ by linarith [hm.2])])
    (by
      filter_upwards with ξ
      have hl := ((show Continuous clip by unfold clip;fun_prop).continuousAt.tendsto.comp
        (off_integral_lim ξ)).pow 2
      simpa [test,clip] using hl)
  simpa using h

#print axioms off_integral_lim
#print axioms off_test_sq_mean_lim
end Vu.DefectCountingTents
