import BourgadeHuang.CountingLawSubsequence
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Characteristic-functions to real weak convergence

Optional independent proof bridge for Vu determinant CLT, using the already
source-elaborated generic tight compact-embedding law theorem in the pinned
external BourgadeHuang library and Mathlib's Gaussian characteristic formula,
Fubini, dominated convergence and characteristic uniqueness. This file needs
the shared external audit olean LEAN_PATH; it is kept outside the default
research proof import tree.  No graph moment input is asserted here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Vu.DefectLevyBridge

def phase (t x : ℝ) : ℂ := Complex.exp ((t*x:ℝ)*Complex.I)

theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re]

def phaseTest (t : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨phase t, by unfold phase; fun_prop⟩ 2 (by
    intro x y
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_eq (by simp [phase_norm]; norm_num))

theorem char_eq_phase_integral (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ x, phase t x ∂μ := by
  rw [charFun_apply_real]
  simp [phase]

theorem charFun_tendsto_weak {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ν)) (t : ℝ) :
    Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop
      (𝓝 (charFun (ν : Measure ℝ) t)) := by
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h (phaseTest t)
  simpa only [char_eq_phase_integral] using H

/-- Actual compact-embedding tightness theorem suffices with
characteristic-function uniqueness to identify every weak limit. -/
theorem weak_of_char_tight (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure ℝ))))
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have ht' : IsTightMeasureSet (Set.range (fun n => (μ (ns n) : Measure ℝ))) :=
    ht.subset (by rintro _ ⟨n,rfl⟩; exact Set.mem_range_self (ns n))
  let e := BourgadeHuang.compactifiedRealCoordinate
  have he := BourgadeHuang.isEmbedding_compactifiedRealCoordinate
  have hem : MeasurableEmbedding e := he.continuous.measurableEmbedding he.injective
  obtain ⟨ρ,r,hr,hl⟩ := BourgadeHuang.laws_subsequence_of_tight_compact_embedding
    e he hem (μ ∘ ns) ht'
  have hρ : ρ = ν := by
    apply Subtype.ext
    change (ρ : Measure ℝ) = (ν : Measure ℝ)
    apply Measure.ext_of_charFun
    funext t
    have Ha := charFun_tendsto_weak hl t
    have Hb := (hchar t).comp (hns.comp hr.tendsto_atTop)
    exact tendsto_nhds_unique Ha Hb
  exact ⟨r, by simpa [hρ] using hl⟩

def probeKernel (v : ℝ≥0) (x : ℝ) : ℝ := Real.exp (-(v:ℝ)*x^2/2)

theorem probe_nonneg (v : ℝ≥0) (x : ℝ) : 0 ≤ probeKernel v x := by
  unfold probeKernel
  positivity

theorem probe_le_one (v : ℝ≥0) (x : ℝ) : probeKernel v x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  change -(v:ℝ)*x^2/2 ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr v.prop) (sq_nonneg x)) (by norm_num)

theorem probe_integrable (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) :
    Integrable (probeKernel v) (μ : Measure ℝ) := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact (by unfold probeKernel; fun_prop : Continuous (probeKernel v)).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (probe_nonneg v x)]
      exact probe_le_one v x)

def probe (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) : ℝ :=
  ∫ x, probeKernel v x ∂(μ : Measure ℝ)

/-- Gaussian averaging converts characteristic functions into a positive
bounded test of the location. -/
theorem gaussian_probe_integral (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) :
    (∫ t, charFun (μ : Measure ℝ) t ∂gaussianReal 0 v) = (probe μ v : ℂ) := by
  have hF : Integrable (Function.uncurry phase)
      ((gaussianReal 0 v).prod (μ : Measure ℝ)) := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (by unfold Function.uncurry phase; fun_prop :
        Continuous (Function.uncurry phase)).aestronglyMeasurable
    · exact Eventually.of_forall (fun p => by simp [Function.uncurry, phase_norm])
  calc
    _ = ∫ t, ∫ x, phase t x ∂(μ : Measure ℝ) ∂gaussianReal 0 v := by
      simp_rw [char_eq_phase_integral]
    _ = ∫ x, ∫ t, phase t x ∂gaussianReal 0 v ∂(μ : Measure ℝ) :=
      integral_integral_swap hF
    _ = ∫ x, (probeKernel v x : ℂ) ∂(μ : Measure ℝ) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        calc
          _ = charFun (gaussianReal 0 v) x := by
            rw [char_eq_phase_integral]
            apply integral_congr_ae
            exact Eventually.of_forall (fun t => by simp [phase, mul_comm t x])
          _ = (probeKernel v x : ℂ) := by
            rw [charFun_gaussianReal]
            change _ = (Real.exp (-(v:ℝ)*x^2/2) : ℂ)
            rw [Complex.ofReal_exp]
            congr 1
            push_cast
            ring)
    _ = _ := integral_complex_ofReal

theorem probe_tendsto_of_char (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) (v : ℝ≥0) :
    Tendsto (fun n => probe (μ n) v) atTop (𝓝 (probe ν v)) := by
  have H := tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 v)
    (F := fun n t => charFun (μ n : Measure ℝ) t)
    (f := fun t => charFun (ν : Measure ℝ) t)
    (fun _ => (1:ℝ))
    (fun n => stronglyMeasurable_charFun.aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall (fun t => norm_charFun_le_one t))
    (Eventually.of_forall hchar)
  simp_rw [gaussian_probe_integral] at H
  simpa using (Complex.continuous_re.tendsto _).comp H

/-- Gaussian probe variance tends to zero on a simple positive sequence. -/
def probeVariance (k : ℕ) : ℝ≥0 :=
  ⟨1 / ((k : ℝ)+1), by positivity⟩

theorem probeVariance_antitone : Antitone probeVariance := by
  intro a b hab
  change 1 / ((b:ℝ)+1) ≤ 1 / ((a:ℝ)+1)
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_right (Nat.cast_le.mpr hab) 1

theorem probe_antitone (μ : ProbabilityMeasure ℝ) : Antitone (probe μ) := by
  intro a b hab
  apply integral_mono (probe_integrable μ b) (probe_integrable μ a)
  intro x
  apply Real.exp_le_exp.mpr
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hh := mul_le_mul_of_nonneg_right hab' (sq_nonneg x)
  linarith

theorem probe_tendsto_one (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun k => probe μ (probeVariance k)) atTop (𝓝 1) := by
  have H := tendsto_integral_of_dominated_convergence (μ := (μ : Measure ℝ))
    (F := fun n x => probeKernel (probeVariance n) x)
    (f := fun _ => (1:ℝ))
    (fun _ => (1:ℝ))
    (fun n => (probe_integrable μ (probeVariance n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (probe_nonneg _ _)]
      exact probe_le_one _ _))
    (Eventually.of_forall (fun x => by
      have h : Tendsto (fun k : ℕ => (probeVariance k : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k => -(probeVariance k:ℝ)*x^2/2) atTop (𝓝 0) := by
        simpa using (((h.neg).mul_const (x^2)).div_const 2)
      simpa [probeKernel] using (Real.continuous_exp.tendsto 0).comp h2))
  simpa [probe] using H

/-- Compact tightness is uniform, including the finitely many early terms. -/
theorem probe_uniform_near_one (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ n : ℕ, 1-δ < probe (μ n) (probeVariance k) := by
  have hlt : 1-δ < (1:ℝ) := sub_lt_self _ hδ
  have eν : ∀ᶠ k in atTop, 1-δ < probe ν (probeVariance k) :=
    (probe_tendsto_one ν).eventually (lt_mem_nhds hlt)
  obtain ⟨k₀,hk₀⟩ := eν.exists
  have eμ : ∀ᶠ n in atTop, 1-δ < probe (μ n) (probeVariance k₀) :=
    (probe_tendsto_of_char μ ν hchar (probeVariance k₀)).eventually (lt_mem_nhds hk₀)
  obtain ⟨N,hN⟩ := eventually_atTop.1 eμ
  have eearly : ∀ᶠ k in atTop, ∀ n ∈ Finset.range N,
      1-δ < probe (μ n) (probeVariance k) := by
    apply (eventually_all_finset (Finset.range N)).2
    intro n hn
    exact (probe_tendsto_one (μ n)).eventually (lt_mem_nhds hlt)
  obtain ⟨k,hk⟩ := (eearly.and (eventually_ge_atTop k₀)).exists
  refine ⟨k, ?_⟩
  intro n
  by_cases hn : n < N
  · exact hk.1 n (Finset.mem_range.mpr hn)
  · exact (hN n (le_of_not_gt hn)).trans_le
      (probe_antitone (μ n) (probeVariance_antitone hk.2))

/-- Gaussian test lower bounds can be converted into tightness without
assuming any moments of the laws. -/
theorem tight_of_char (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    IsTightMeasureSet (Set.range (fun n => (μ n : Measure ℝ))) := by
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅, isCompact_empty, fun η hη => by simp [htop]⟩
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let c : ℝ := 1 - Real.exp (-(1:ℝ)/2)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨k,hk⟩ := probe_uniform_near_one μ ν hchar (c*ε.toReal) (mul_pos hc hδ)
  let R : ℝ := (k:ℝ)+1
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨n,rfl⟩
  let f : ℝ → ℝ := fun x => 1 - probeKernel (probeVariance k) x
  have hfn : ∀ x, 0 ≤ f x := fun x => sub_nonneg.mpr (probe_le_one _ _)
  have hfi : Integrable f (μ n : Measure ℝ) :=
    (integrable_const 1).sub (probe_integrable _ _)
  have hint : (∫ x, f x ∂(μ n : Measure ℝ)) = 1 - probe (μ n) (probeVariance k) := by
    rw [show f = (fun x => (1:ℝ) - probeKernel (probeVariance k) x) from rfl,
      integral_sub (integrable_const _) (probe_integrable _ _)]
    simp [probe]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := (μ n : Measure ℝ)) (Eventually.of_forall hfn) hfi c
  change c * ((μ n : Measure ℝ) {x | c ≤ f x}).toReal ≤ _ at hm
  rw [hint] at hm
  have htail : ((μ n : Measure ℝ) {x | c ≤ f x}).toReal ≤ ε.toReal := by
    apply le_of_lt
    apply (mul_lt_mul_left hc).mp
    exact hm.trans_lt (by linarith [hk n])
  have hsub : (Metric.closedBall (0:ℝ) R)ᶜ ⊆ {x | c ≤ f x} := by
    intro x hx
    have hn : R < |x| := by
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs, not_le] using hx
    have hx1 : 1 ≤ |x| := hR.trans hn.le
    have hx2 : R ≤ x^2 := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx1)]
    have hv : 1 ≤ (probeVariance k : ℝ)*x^2 := by
      change 1 ≤ (1/R)*x^2
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ (by linarith : 0 < R)).mpr (by simpa using hx2)
    change c ≤ 1 - probeKernel (probeVariance k) x
    dsimp [c,probeKernel]
    have he : Real.exp (-(probeVariance k:ℝ)*x^2/2) ≤ Real.exp (-(1:ℝ)/2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  calc
    _ ≤ (μ n : Measure ℝ) {x | c ≤ f x} := measure_mono hsub
    _ = ENNReal.ofReal (((μ n : Measure ℝ) {x | c ≤ f x}).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal htail
    _ = ε := ENNReal.ofReal_toReal htop

/-- Genuine real Lévy continuity theorem for sequences of probability
measures, using only the named compact-embedding theorem. -/
theorem weak_of_char (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    Tendsto μ atTop (𝓝 ν) :=
  weak_of_char_tight μ ν (tight_of_char μ ν hchar) hchar

/-- The actual standard Gaussian law, not an abstract characteristic
function target. -/
def standardNormal : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

theorem standardNormal_char (t : ℝ) :
    charFun (standardNormal : Measure ℝ) t = (Real.exp (-(t^2)/2) : ℂ) := by
  change charFun (gaussianReal 0 1) t = _
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem weak_of_standard_normal_char (μ : ℕ → ProbabilityMeasure ℝ)
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (Real.exp (-(t^2)/2) : ℂ))) :
    Tendsto μ atTop (𝓝 standardNormal) := by
  apply weak_of_char
  intro t
  rw [standardNormal_char]
  exact hchar t

#print axioms weak_of_standard_normal_char

#print axioms tight_of_char
#print axioms weak_of_char

#print axioms weak_of_char_tight
#print axioms gaussian_probe_integral
#print axioms probe_tendsto_of_char

end Vu.DefectLevyBridge
