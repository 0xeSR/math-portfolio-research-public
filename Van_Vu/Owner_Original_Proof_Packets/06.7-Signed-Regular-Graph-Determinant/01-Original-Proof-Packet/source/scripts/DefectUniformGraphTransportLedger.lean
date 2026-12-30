import scripts.DefectUniformGraphEndpoint
import Vu.DefectTransportLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Height-dependent conditional transport on the exact graph model

This replaces the smoothed characteristic-convergence premise of the
endpoint skeleton by an explicit finite-height ODE ledger on the actual
normalized determinant characteristic function. The source is the
mesoscopic drift and half-variance calculation in the reviewed manuscript.
All graph-specific stochastic estimates remain explicit premises.
-/

noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology BigOperators Classical
namespace Vu.DefectUniformGraphTransportLedger

open Vu.DefectUniformGraphEndpoint Vu.DefectLevyBridge

/-- Integral bound for a complex ODE with positive real integrating factor,
requiring derivatives only on the actual band, not at zero or negative
heights where the determinant may have a real pole. -/
theorem backward_complex_band (a b : ℝ) (hab : a ≤ b)
    (A p : ℝ → ℝ) (F e : ℝ → ℂ)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (p x) x)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (p x • F x+e x) x)
    (he : ContinuousOn e (Icc a b)) (hA0 : A a = 0)
    (hAn : ∀ x ∈ Icc a b, 0 ≤ A x) :
    ‖F a - (Real.exp (-A b):ℂ)*F b‖ ≤ ∫ x in a..b, ‖e x‖ := by
  have hAc : ContinuousOn A (Icc a b) :=
    fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x => Real.exp (-A x) • e x) (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hAc.neg).smul he
  have hint : IntervalIntegrable (fun x => Real.exp (-A x) • e x) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  have hh : ∀ x ∈ Icc a b, HasDerivAt (fun t => Real.exp (-A t) • F t)
      (Real.exp (-A x) • e x) x := by
    intro x hx
    convert (hA x hx).neg.exp.smul (hF x hx) using 1
    simp only [Complex.real_smul]
    push_cast
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hab] using hh) hint
  rw [hA0, neg_zero, Real.exp_zero, one_smul] at H
  calc
    _ = ‖∫ x in a..b, Real.exp (-A x) • e x‖ := by
      rw [H, norm_sub_rev]
      simp [Complex.real_smul]
    _ ≤ ∫ x in a..b, ‖Real.exp (-A x) • e x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ _ := by
      apply integral_mono_on hab (hc.norm.intervalIntegrable_of_Icc hab)
        (he.norm.intervalIntegrable_of_Icc hab)
      intro x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hAn x hx)))

/-- Full normalized, centered smoothed determinant at an arbitrary height. -/
def heightNormalized (N d : ℕ) (η : ℝ) (g : RegularGraph N d) : ℝ :=
  (smoothedLogDet g η - (N:ℝ)*mckayPotential d η) / Real.sqrt (Real.log (N:ℝ))

def charAtHeight (N d : ℕ) [Nonempty (RegularGraph N d)]
    (u η : ℝ) : ℂ :=
  charFun (graphLawMap N d (heightNormalized N d η) : Measure ℝ) u

theorem charAtHeight_lower (N d B : ℕ) [Nonempty (RegularGraph N d)] (u : ℝ) :
    charAtHeight N d u (etaLower N B) = charFun (smoothLaw N d B : Measure ℝ) u :=
  rfl

/-- Explicit drift coefficient from the weighted half-variance identity.
The imaginary full-tree diagonal is cavityU/(1+cavityU²). -/
def kappa (d : ℕ) (η : ℝ) : ℝ :=
  4*(1-2/(d:ℝ))*η/(d:ℝ)+
    8*(1+η^2/(d:ℝ)^2)*(cavityU d η/(1+(cavityU d η)^2))

def kappa0 (d : ℕ) : ℝ := 8*Real.sqrt ((d:ℝ)-1)/(d:ℝ)

def rate (N d : ℕ) (u η : ℝ) : ℝ :=
  u^2*kappa0 d/(2*Real.log (N:ℝ)*η*kappa d η)

def accumulatedRate (N d B : ℕ) (u η : ℝ) : ℝ :=
  ∫ t in etaLower N B..η, rate N d u t

/-- The explicit finite-height ODE, integrated error and coarse endpoint
obligations. The primitive derivative/nonnegativity/limit fields are
deterministic integral obligations, stated here so they can be separately
discharged; the remaining fields are the new actual graph estimates. -/
structure TransportLedger (N : ℕ → ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] where
  upperHeight : ℕ → ℝ
  residual : ℝ → ℕ → ℝ → ℂ
  orderedBand : ∀ n, etaLower (N n) B ≤ upperHeight n
  primitive_derivative : ∀ u n η, η ∈ Icc (etaLower (N n) B) (upperHeight n) →
    HasDerivAt (accumulatedRate (N n) d B u) (rate (N n) d u η) η
  primitive_nonnegative : ∀ u n η, η ∈ Icc (etaLower (N n) B) (upperHeight n) →
    0 ≤ accumulatedRate (N n) d B u η
  primitive_limit : ∀ u : ℝ, Tendsto
    (fun n => accumulatedRate (N n) d B u (upperHeight n)) atTop (𝓝 (u^2/2))
  actual_characteristic_ode : ∀ u n η,
    η ∈ Icc (etaLower (N n) B) (upperHeight n) →
    HasDerivAt (charAtHeight (N n) d u)
      (rate (N n) d u η • charAtHeight (N n) d u η+residual u n η) η
  residual_continuous : ∀ u n,
    ContinuousOn (residual u n) (Icc (etaLower (N n) B) (upperHeight n))
  residual_integral_vanishes : ∀ u : ℝ, Tendsto
    (fun n => ∫ η in etaLower (N n) B..upperHeight n, ‖residual u n η‖)
    atTop (𝓝 0)
  coarse_characteristic_limit : ∀ u : ℝ, Tendsto
    (fun n => charAtHeight (N n) d u (upperHeight n)) atTop (𝓝 1)

theorem TransportLedger.smoothed_characteristic_limit (N : ℕ → ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] (L : TransportLedger N d B) (u : ℝ) :
    Tendsto (fun n => charFun (smoothLaw (N n) d B : Measure ℝ) u) atTop
      (𝓝 (Real.exp (-(u^2)/2) : ℂ)) := by
  have hh := Vu.DefectTransportLimit.backward_characteristic_limit
    (fun n => charAtHeight (N n) d u (etaLower (N n) B))
    (fun n => charAtHeight (N n) d u (L.upperHeight n))
    (fun n => accumulatedRate (N n) d B u (L.upperHeight n))
    (fun n => ∫ η in etaLower (N n) B..L.upperHeight n, ‖L.residual u n η‖)
    (u^2/2) (L.primitive_limit u) (L.coarse_characteristic_limit u)
    (L.residual_integral_vanishes u) (fun n =>
      backward_complex_band (etaLower (N n) B) (L.upperHeight n) (L.orderedBand n)
        (accumulatedRate (N n) d B u) (rate (N n) d u)
        (charAtHeight (N n) d u) (L.residual u n)
        (L.primitive_derivative u n) (L.actual_characteristic_ode u n)
        (L.residual_continuous u n) (by simp [accumulatedRate])
        (L.primitive_nonnegative u n))
  simpa only [charAtHeight_lower, neg_div] using hh

/-- Endpoint on the actual graph space with the transport premise
specifically decomposed into the actual ODE and integrated forcing, coarse
endpoint and exact primitive fields. All graph-specific assumptions are
still hypotheses, not kernel-discharged in this file. -/
theorem determinant_limit_of_transport_ledger (N : ℕ → ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] (hd : 3≤d)
    (hN : Tendsto N atTop atTop) (L : TransportLedger N d B)
    (hsmooth : ∀ b > 0, Tendsto
      (fun n => (regularGraphLaw (N n) d).real
        {g | b < |realNormalized (N n) d g-smoothNormalized (N n) d B g|})
      atTop (𝓝 0))
    (hnonsing : Tendsto
      (fun n => (regularGraphLaw (N n) d).real {g | detReal g = 0}) atTop (𝓝 0)) :
    Tendsto (fun n => realLaw (N n) d) atTop (𝓝 standardNormal) ∧
      Tendsto (fun n => (regularGraphLaw (N n) d).real {g | detReal g = 0}) atTop (𝓝 0) :=
  determinant_magnitude_limit_of_estimates N d B
    ⟨hd,hN,L.smoothed_characteristic_limit N d B,hsmooth,hnonsing⟩

#print axioms backward_complex_band
#print axioms TransportLedger.smoothed_characteristic_limit
#print axioms determinant_limit_of_transport_ledger

end Vu.DefectUniformGraphTransportLedger
