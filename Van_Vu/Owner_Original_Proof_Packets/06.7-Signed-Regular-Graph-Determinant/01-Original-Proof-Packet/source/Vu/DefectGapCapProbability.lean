import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/- Actual probability implication for microscopic smoothing. A random gap
away from zero with probability approaching one as delta decreases,
a tight scalar cap, and a deterministic C(delta)*cap error bound give
vanishing normalized error in probability. No moments of logdet or
graph-specific spectral assertions are assumed. -/
namespace Vu.DefectGapCapProbability
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

theorem normalized_gap_cap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (gap cap err : ∀ n, Ω n→ℝ) (C scale : ℝ→ℝ)
    (hC : ∀ δ>0, 0≤C δ)
    (hscale : Tendsto (fun n : ℕ => scale n) atTop atTop)
    (hgap : ∀ ε>0, ∃ δ>0, ∀ᶠ n in atTop,
      (μ n).real {w | gap n w < δ} < ε)
    (hcap : ∀ ε>0, ∃ R>0, ∀ᶠ n in atTop,
      (μ n).real {w | R < cap n w} < ε)
    (hbound : ∀ δ>0, ∀ n w, δ≤gap n w → |err n w|≤C δ*cap n w) :
    ∀ b>0, Tendsto (fun n => (μ n).real {w | b < |err n w/scale n|})
      atTop (𝓝 0) := by
  intro b hb
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ, hg⟩ := hgap (ε/3) (by positivity)
  obtain ⟨R,hR,hc⟩ := hcap (ε/3) (by positivity)
  have hs : ∀ᶠ n : ℕ in atTop, max 1 (C δ*R/b) < scale n :=
    hscale.eventually (eventually_gt_atTop _)
  filter_upwards [hg,hc,hs] with n hgn hcn hsn
  have hscalePos : 0<scale n := lt_trans zero_lt_one
    (lt_of_le_of_lt (le_max_left _ _) hsn)
  have hr : C δ*R < b*scale n := by
    have hh := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) hsn)
    simpa [mul_comm] using hh
  have hsub : {w | b < |err n w/scale n|} ⊆
      {w | gap n w < δ} ∪ {w | R < cap n w} := by
    intro w hw
    by_contra hbad
    have hg' : δ≤gap n w := le_of_not_gt (fun h => hbad (Or.inl h))
    have hc' : cap n w≤R := le_of_not_gt (fun h => hbad (Or.inr h))
    have he := (hbound δ hδ n w hg').trans (mul_le_mul_of_nonneg_left hc' (hC δ hδ))
    have hle : |err n w/scale n|≤b := by
      rw [abs_div,abs_of_pos hscalePos]
      apply (div_le_iff₀ hscalePos).2
      exact he.trans hr.le
    exact (not_lt_of_ge hle) hw
  have hprob : (μ n).real {w | b < |err n w/scale n|} ≤
      (μ n).real {w | gap n w < δ} + (μ n).real {w | R < cap n w} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  linarith

#print axioms normalized_gap_cap
end
end Vu.DefectGapCapProbability
