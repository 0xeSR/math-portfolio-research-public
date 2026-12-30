import scripts.DefectActualSpectralLog
import scripts.DefectOrderedUpperBand
import scripts.DefectActualPotentialDeriv
import Vu.DefectGapCapProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
Kernel replay: Lean 4.19 clean exit0, standard axioms only. The last ordered endpoint uses the unconditional ODE interface; see DefectGeometryConditionedBand for the precise conditioning bridge.

# Actual regular graph microscopic smoothing probability bridge

The exact scaled eigenvalue gap and normalized imaginary resolvent
cap are concrete functions of the actual adjacency spectrum. Apply
the checked generic probability lemma to conclude the normalized
micro-to-real displacement tends to zero. The spectral gap law and
cap tightness remain separate probabilistic hypotheses (HHW and the
finite cap argument), as does the intermediate-to-micro transfer.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators Classical
namespace Vu.DefectActualMicroscopicTransfer
open Vu.DefectUniformGraphEndpoint Vu.DefectActualSpectralLog

def densityZero (d : ℕ) : ℝ := Real.sqrt ((d:ℝ)-1)/(d:ℝ)

theorem densityZero_pos (d : ℕ) (hd : 3≤d) : 0<densityZero d := by
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  have hq : 0<(d:ℝ)-1 := by linarith
  unfold densityZero
  positivity

def microScale (N d : ℕ) : ℝ := (N:ℝ)*densityZero d

theorem microScale_pos (N d : ℕ) (hN : 0<N) (hd : 3≤d) :
    0<microScale N d := by
  exact mul_pos (by exact_mod_cast hN) (densityZero_pos d hd)

def microHeight (N d : ℕ) (Y : ℝ) : ℝ := Y/microScale N d

def scaledEigenvalue {N d : ℕ} (g : RegularGraph N d) (i : Fin N) : ℝ :=
  microScale N d*actualEigenvalue g i

def microscopicGap {N d : ℕ} (hN : 0<N) (g : RegularGraph N d) : ℝ :=
  Finset.univ.inf' ⟨⟨0,hN⟩,Finset.mem_univ _⟩ (fun i => |scaledEigenvalue g i|)

theorem microscopicGap_le {N d : ℕ} (hN : 0<N) (g : RegularGraph N d) (i : Fin N) :
    microscopicGap hN g≤|scaledEigenvalue g i| :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem microscopicGap_lt_iff {N d : ℕ} (hN : 0<N) (g : RegularGraph N d) (δ : ℝ) :
    microscopicGap hN g<δ ↔ ∃ i, |scaledEigenvalue g i|<δ := by
  unfold microscopicGap
  rw [Finset.inf'_lt_iff]
  simp

/-- Actual normalized imaginary scalar trace at height 1/(Nρπ). -/
def microscopicCap {N d : ℕ} (g : RegularGraph N d) : ℝ :=
  (1/microScale N d)*(Matrix.trace
    ((g.val.adjMatrix ℂ-
      (((1/microScale N d:ℝ):ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ))⁻¹)).im

theorem microscopicCap_eq_sum {N d : ℕ} (g : RegularGraph N d) (hN : 0<N) (hd : 3≤d) :
    microscopicCap g=∑ i, 1/(1+(scaledEigenvalue g i)^2) :=
  (actual_micro_cap_trace g (microScale N d) (microScale_pos N d hN hd)).symm

def microError {N d : ℕ} (g : RegularGraph N d) (Y : ℝ) : ℝ :=
  smoothedLogDet g (microHeight N d Y)-logDetReal g

theorem microError_bound {N d : ℕ} (g : RegularGraph N d)
    (hN : 0<N) (hd : 3≤d) (Y δ : ℝ) (hY : 0<Y) (hδ : 0<δ)
    (hgap : δ≤microscopicGap hN g) :
    |microError g Y|≤(Y^2*(1+1/δ^2)/2)*microscopicCap g := by
  have H := actual_micro_gap_bound g (microScale N d) Y δ
    (microScale_pos N d hN hd) hY hδ
    (fun i => hgap.trans (microscopicGap_le hN g i))
  rw [microscopicCap_eq_sum g hN hd, microError, microHeight, abs_of_nonneg H.1]
  exact H.2

def microscopicCenteredNormalized (N d : ℕ) (Y : ℝ) (g : RegularGraph N d) : ℝ :=
  (smoothedLogDet g (microHeight N d Y)-(N:ℝ)*mckayPotential d (microHeight N d Y))/
    Real.sqrt (Real.log (N:ℝ))

/-- ACTUAL finite uniform graph gap-and-cap implication: only the gap law
and scalar resolvent tightness are external/proof obligations. -/
theorem actual_micro_error_vanishes (N : ℕ → ℕ) (d : ℕ) (Y : ℝ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hd : 3≤d) (hY : 0<Y) (hN : ∀ n, 0<N n) (hNinf : Tendsto N atTop atTop)
    (hgap : ∀ ε>0, ∃ δ>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | ∃ i, |scaledEigenvalue g i|<δ}<ε)
    (hcap : ∀ ε>0, ∃ R>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | R<microscopicCap g}<ε) :
    ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |microError g Y/Real.sqrt (Real.log ((N n):ℝ))|}) atTop (𝓝 0) := by
  let scale : ℝ → ℝ := fun r => Real.sqrt (Real.log ((N ⌊r⌋₊):ℝ))
  have hnreal : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNinf
  have hscale : Tendsto (fun n : ℕ => scale n) atTop atTop := by
    simpa [scale,Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).comp
        (Real.tendsto_log_atTop.comp hnreal)
  have hgap' : ∀ ε>0, ∃ δ>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | microscopicGap (hN n) g<δ}<ε := by
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := hgap ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [H] with n hn
    simpa only [microscopicGap_lt_iff] using hn
  have H := Vu.DefectGapCapProbability.normalized_gap_cap
    (fun n => regularGraphLaw (N n) d)
    (fun n g => microscopicGap (hN n) g)
    (fun n g => microscopicCap g)
    (fun n g => microError g Y)
    (fun δ => Y^2*(1+1/δ^2)/2) scale
    (by intro δ hδ; positivity) hscale hgap' hcap
    (fun δ hδ n g hg => microError_bound g (hN n) hd Y δ hY hδ hg)
  simpa [scale] using H

/-- Combine micro-to-real displacement, deterministic center bias, and
the separate mesoscopic-to-micro centered smoothing estimate. This gives
exactly the smoothing field of the actual graph endpoint law. -/
theorem actual_smoothing_of_micro_and_center (N : ℕ → ℕ) (d B : ℕ) (Y : ℝ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hmicro : ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |microError g Y/Real.sqrt (Real.log ((N n):ℝ))|}) atTop (𝓝 0))
    (hcenter : Tendsto (fun n => ((N n):ℝ)*
      (mckayPotential d (microHeight (N n) d Y)-center d)/
        Real.sqrt (Real.log ((N n):ℝ))) atTop (𝓝 0))
    (hmeso : ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |microscopicCenteredNormalized (N n) d Y g-
        smoothNormalized (N n) d B g|}) atTop (𝓝 0)) :
    ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |realNormalized (N n) d g-smoothNormalized (N n) d B g|})
      atTop (𝓝 0) := by
  intro b hb
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hm := (hmicro (b/3) (by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ)<ε/3 by positivity))
  have hme := (hmeso (b/3) (by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ)<ε/3 by positivity))
  have hc := (Metric.tendsto_nhds.mp hcenter) (b/3) (by positivity)
  filter_upwards [hm,hme,hc] with n hmn hmen hcn
  rw [Real.dist_eq,sub_zero] at hcn
  let scale := Real.sqrt (Real.log ((N n):ℝ))
  let bias := ((N n):ℝ)*(mckayPotential d (microHeight (N n) d Y)-center d)/scale
  let E1 : Set (RegularGraph (N n) d) := {g | b/3< |microError g Y/scale|}
  let E2 : Set (RegularGraph (N n) d) :=
    {g | b/3< |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g|}
  have hsub : {g | b< |realNormalized (N n) d g-smoothNormalized (N n) d B g|} ⊆ E1∪E2 := by
    intro g hg
    by_contra hbad
    have h1 : |microError g Y/scale|≤b/3 := le_of_not_gt (fun h=>hbad (Or.inl h))
    have h2 : |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g|≤b/3 :=
      le_of_not_gt (fun h=>hbad (Or.inr h))
    have hid : realNormalized (N n) d g-smoothNormalized (N n) d B g =
        -(microError g Y/scale)+bias+
          (microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g) := by
      unfold realNormalized microError microscopicCenteredNormalized
      dsimp [scale,bias]
      ring
    have H : |realNormalized (N n) d g-smoothNormalized (N n) d B g|≤b := by
      rw [hid]
      calc
        _ ≤ |-(microError g Y/scale)+bias|+
          |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g| :=
          abs_add_le _ _
        _ ≤ |microError g Y/scale|+|bias|+
          |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g| := by
            have H := abs_add_le (-(microError g Y/scale)) bias
            rw [abs_neg] at H
            linarith
        _ ≤ _ := by
          have hh : |bias|<b/3 := hcn
          linarith
    exact (not_lt_of_ge H) hg
  have hprob := (measureReal_mono hsub (μ:=regularGraphLaw (N n) d)).trans
    (measureReal_union_le (μ:=regularGraphLaw (N n) d) E1 E2)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  dsimp [E1,E2,scale] at hprob
  linarith

/-- The same actual fixed-energy no-small-eigenvalue input already
implies nonsingularity. No extra determinant-zero probability premise
is necessary once the gap law is supplied. -/
theorem actual_nonsingularity_from_gap (N : ℕ → ℕ) (d : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hgap : ∀ ε>0, ∃ δ>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | ∃ i, |scaledEigenvalue g i|<δ}<ε) :
    Tendsto (fun n => (regularGraphLaw (N n) d).real {g | detReal g=0}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hgap ε hε
  filter_upwards [he] with n hn
  have hsub : {g : RegularGraph (N n) d | detReal g=0} ⊆
      {g | ∃ i, |scaledEigenvalue g i|<δ} := by
    intro g hg
    change detReal g=0 at hg
    rw [actual_det_eq_prod] at hg
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.1 hg
    exact ⟨i,by simp [scaledEigenvalue,hi,hδ]⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hn

/-- Exact model-level smoothing from the gap/cap law and mesoscopic-to-
micro centered displacement; the deterministic center bias is now proved. -/
theorem actual_smoothing_from_gap_cap (N : ℕ → ℕ) (d B : ℕ) (Y : ℝ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hd : 3≤d) (hY : 0<Y) (hN : ∀ n, 0<N n) (hNinf : Tendsto N atTop atTop)
    (hgap : ∀ ε>0, ∃ δ>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | ∃ i, |scaledEigenvalue g i|<δ}<ε)
    (hcap : ∀ ε>0, ∃ R>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | R<microscopicCap g}<ε)
    (hmeso : ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |microscopicCenteredNormalized (N n) d Y g-
        smoothNormalized (N n) d B g|}) atTop (𝓝 0)) :
    ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |realNormalized (N n) d g-smoothNormalized (N n) d B g|})
      atTop (𝓝 0) := by
  apply actual_smoothing_of_micro_and_center N d B Y
    (actual_micro_error_vanishes N d Y hd hY hN hNinf hgap hcap) _ hmeso
  simpa [microHeight,microScale] using
    Vu.DefectActualPotentialDeriv.normalized_potential_bias N d Y (densityZero d)
      hd hY (densityZero_pos d hd) hN hNinf

/-- Preferred shortest-proof interface: ordered compact coarse endpoint
and small-upper-height transport, not a fixed logarithmic shrinking
coarse limit. This incorporates all actual model gap and cap bridges. -/
theorem actual_magnitude_limit_from_ordered_graph_inputs (N : ℕ → ℕ)
    (d B : ℕ) (Y : ℝ) [∀ n, Nonempty (RegularGraph (N n) d)]
    (hd : 3≤d) (hY : 0<Y) (hN : ∀ n, 1<N n) (hNinf : Tendsto N atTop atTop)
    (L : Vu.DefectOrderedUpperBand.OrderedGraphTransport N d B)
    (hgap : ∀ ε>0, ∃ δ>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | ∃ i, |scaledEigenvalue g i|<δ}<ε)
    (hcap : ∀ ε>0, ∃ R>0, ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | R<microscopicCap g}<ε)
    (hmeso : ∀ b>0, Tendsto (fun n => (regularGraphLaw (N n) d).real
      {g | b< |microscopicCenteredNormalized (N n) d Y g-
        smoothNormalized (N n) d B g|}) atTop (𝓝 0)) :
    Tendsto (fun n => realLaw (N n) d) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
      Tendsto (fun n => (regularGraphLaw (N n) d).real {g | detReal g=0}) atTop (𝓝 0) :=
  determinant_magnitude_limit_of_estimates N d B
    ⟨hd,hNinf,L.smoothed_limit N d B hN hNinf hd,
      actual_smoothing_from_gap_cap N d B Y hd hY
        (fun n => (Nat.zero_lt_one.trans (hN n))) hNinf hgap hcap hmeso,
      actual_nonsingularity_from_gap N d hgap⟩

#print axioms actual_magnitude_limit_from_ordered_graph_inputs

#print axioms actual_nonsingularity_from_gap
#print axioms actual_smoothing_from_gap_cap

#print axioms microscopicCap_eq_sum
#print axioms microError_bound
#print axioms actual_micro_error_vanishes
#print axioms actual_smoothing_of_micro_and_center

end Vu.DefectActualMicroscopicTransfer
