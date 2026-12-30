import scripts.DefectUniformGraphTransportLedger
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-!
# Deterministic coefficient primitive and Gaussian scaling for Vu 6.7

Discharges the nonnegative primitive, derivative, and normalized limit
of the explicit mesoscopic coefficient, under positive logarithmic band
and its deterministic normalized log length. The graph-specific ODE,
coarse phase, and residual bounds remain separate hypotheses.
-/

noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology
namespace Vu.DefectTransportCoefficient
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger

theorem cavityU_pos (d : ℕ) (η : ℝ) (hd : 3 ≤ d) (hη : 0 ≤ η) :
    0 < cavityU d η := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  unfold cavityU
  exact div_pos (by norm_num) (add_pos_of_nonneg_of_pos hη
    (Real.sqrt_pos.2 (by positivity)))

theorem kappa_pos (d : ℕ) (η : ℝ) (hd : 3 ≤ d) (hη : 0 ≤ η) :
    0 < kappa d η := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  have hu := cavityU_pos d η hd hη
  have h1 : 0 ≤ 1-2/(d:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hdp).2 (by linarith))
  unfold kappa
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem kappa0_pos (d : ℕ) (hd : 3 ≤ d) : 0 < kappa0 d := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  unfold kappa0
  positivity

theorem kappa_at_zero (d : ℕ) (hd : 3 ≤ d) : kappa d 0 = kappa0 d := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  have hdp : 0 < (d:ℝ) := by linarith
  have hs : Real.sqrt ((d:ℝ)-1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  unfold kappa kappa0
  rw [cavityU_zero d hd]
  simp only [mul_zero, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, mul_one]
  rw [div_pow, one_pow, Real.sq_sqrt hq.le]
  field_simp [ne_of_gt hq, ne_of_gt hdp, hs, Real.sq_sqrt hq.le]

theorem cavityU_continuousAt (d : ℕ) (η : ℝ) (hd : 3 ≤ d) (hη : 0 ≤ η) :
    ContinuousAt (cavityU d) η := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  unfold cavityU
  apply continuousAt_const.div (by fun_prop)
  exact ne_of_gt (add_pos_of_nonneg_of_pos hη (Real.sqrt_pos.2 (by positivity)))

theorem kappa_continuousAt (d : ℕ) (η : ℝ) (hd : 3 ≤ d) (hη : 0 ≤ η) :
    ContinuousAt (kappa d) η := by
  have hu := cavityU_continuousAt d η hd hη
  have hq : ContinuousAt (fun t => cavityU d t/(1+(cavityU d t)^2)) η :=
    hu.div (continuousAt_const.add (hu.pow 2)) (by positivity)
  unfold kappa
  exact (by fun_prop : ContinuousAt (fun t : ℝ => 4*(1-2/(d:ℝ))*t/(d:ℝ)) η).add
    ((by fun_prop : ContinuousAt (fun t : ℝ => 8*(1+t^2/(d:ℝ)^2)) η).mul hq)

theorem ratio_continuousAt_zero (d : ℕ) (hd : 3≤d) :
    ContinuousAt (fun η => kappa0 d/kappa d η) 0 :=
  continuousAt_const.div (kappa_continuousAt d 0 hd le_rfl)
    (ne_of_gt (kappa_pos d 0 hd le_rfl))

theorem ratio_at_zero (d : ℕ) (hd : 3≤d) : kappa0 d/kappa d 0 = 1 := by
  rw [kappa_at_zero d hd, div_self (ne_of_gt (kappa0_pos d hd))]

theorem etaLower_pos (N B : ℕ) (hN : 1 < N) : 0 < etaLower N B := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  unfold etaLower
  exact div_pos (pow_pos (Real.log_pos hN') _) (by positivity)

theorem rate_nonneg (N d : ℕ) (u η : ℝ) (hN : 1<N) (hd : 3≤d) (hη : 0<η) :
    0 ≤ rate N d u η := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hk := kappa_pos d η hd hη.le
  have hk0 := kappa0_pos d hd
  have hlog := Real.log_pos hN'
  unfold rate
  positivity

theorem rate_continuousAt (N d : ℕ) (u η : ℝ) (hN : 1<N) (hd : 3≤d) (hη : 0<η) :
    ContinuousAt (rate N d u) η := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hk := kappa_pos d η hd hη.le
  have hlog := Real.log_pos hN'
  have hkc := kappa_continuousAt d η hd hη.le
  unfold rate
  apply continuousAt_const.div
    ((by fun_prop : ContinuousAt (fun t : ℝ => 2*Real.log (N:ℝ)*t) η).mul hkc)
  positivity

theorem rate_measurable (N d : ℕ) (u : ℝ) : Measurable (rate N d u) := by
  unfold rate kappa cavityU
  fun_prop

theorem accumulatedRate_deriv (N d B : ℕ) (u η : ℝ)
    (hN : 1<N) (hd : 3≤d) (hη : 0<η) :
    HasDerivAt (accumulatedRate N d B u) (rate N d u η) η := by
  have ha := etaLower_pos N B hN
  have hc : ContinuousOn (rate N d u) (uIcc (etaLower N B) η) := by
    intro x hx
    apply (rate_continuousAt N d u x hN hd _).continuousWithinAt
    exact (lt_min ha hη).trans_le hx.1
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (rate_measurable N d u).stronglyMeasurable.stronglyMeasurableAtFilter
    (rate_continuousAt N d u η hN hd hη)

theorem accumulatedRate_nonneg (N d B : ℕ) (u η : ℝ)
    (hN : 1<N) (hd : 3≤d) (hband : etaLower N B ≤ η) :
    0 ≤ accumulatedRate N d B u η := by
  unfold accumulatedRate
  apply intervalIntegral.integral_nonneg hband
  intro x hx
  exact rate_nonneg N d u x hN hd ((etaLower_pos N B hN).trans_le hx.1)

def leadingBand (N B : ℕ) (u H : ℝ) : ℝ :=
  (u^2/2)*(Real.log (H/etaLower N B)/Real.log (N:ℝ))

theorem leadingBand_nonneg (N B : ℕ) (u H : ℝ) (hN : 1<N)
    (hband : etaLower N B ≤ H) : 0 ≤ leadingBand N B u H := by
  have hN' : (1:ℝ)<N := by exact_mod_cast hN
  have ha := etaLower_pos N B hN
  have hlog : 0 ≤ Real.log (H/etaLower N B) :=
    Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hband))
  unfold leadingBand
  positivity

/-- Uniform coefficient ratio error on the shrinking interval directly
controls its integrated exponent, with exact logarithmic normalization. -/
theorem accumulatedRate_band_error (N d B : ℕ) (u H δ : ℝ)
    (hN : 1<N) (hd : 3≤d) (hδ : 0≤δ) (hband : etaLower N B ≤ H)
    (hdev : ∀ x ∈ Icc (etaLower N B) H, |kappa0 d/kappa d x-1| ≤ δ) :
    |accumulatedRate N d B u H-leadingBand N B u H| ≤ δ*leadingBand N B u H := by
  have hN' : (1:ℝ)<N := by exact_mod_cast hN
  have hlog := Real.log_pos hN'
  have ha := etaLower_pos N B hN
  have hHp : 0<H := ha.trans_le hband
  let c : ℝ := u^2/(2*Real.log (N:ℝ))
  have hc : 0≤c := by dsimp [c]; positivity
  let base : ℝ → ℝ := fun x => c*x⁻¹
  have hbc : ContinuousOn base (Icc (etaLower N B) H) := by
    intro x hx
    have hxp : 0<x := ha.trans_le hx.1
    exact (continuousAt_const.mul (continuousAt_id.inv₀ (ne_of_gt hxp))).continuousWithinAt
  have hrc : ContinuousOn (rate N d u) (Icc (etaLower N B) H) := by
    intro x hx
    exact (rate_continuousAt N d u x hN hd (ha.trans_le hx.1)).continuousWithinAt
  have hbi : IntervalIntegrable base volume (etaLower N B) H := hbc.intervalIntegrable_of_Icc hband
  have hri : IntervalIntegrable (rate N d u) volume (etaLower N B) H := hrc.intervalIntegrable_of_Icc hband
  have hbI : (∫ x in etaLower N B..H, base x) = leadingBand N B u H := by
    unfold base leadingBand c
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hHp]
    ring
  have hfactor : ∀ x ∈ Icc (etaLower N B) H,
      rate N d u x = (kappa0 d/kappa d x)*base x := by
    intro x hx
    have hxp := ha.trans_le hx.1
    have hk := kappa_pos d x hd hxp.le
    unfold rate base c
    field_simp [ne_of_gt hlog, ne_of_gt hxp, ne_of_gt hk] <;> ring
  have hl : (∫ x in etaLower N B..H, (1-δ)*base x) ≤
      ∫ x in etaLower N B..H, rate N d u x := by
    apply integral_mono_on hband (hbi.const_mul _) hri
    intro x hx
    rw [hfactor x hx]
    have hbn : 0≤base x := mul_nonneg hc (inv_nonneg.mpr (ha.trans_le hx.1).le)
    apply mul_le_mul_of_nonneg_right _ hbn
    have h := (abs_le.mp (hdev x hx)).1
    linarith
  have hh : (∫ x in etaLower N B..H, rate N d u x) ≤
      ∫ x in etaLower N B..H, (1+δ)*base x := by
    apply integral_mono_on hband hri (hbi.const_mul _)
    intro x hx
    rw [hfactor x hx]
    have hbn : 0≤base x := mul_nonneg hc (inv_nonneg.mpr (ha.trans_le hx.1).le)
    apply mul_le_mul_of_nonneg_right _ hbn
    have h := (abs_le.mp (hdev x hx)).2
    linarith
  rw [intervalIntegral.integral_const_mul,hbI] at hl hh
  unfold accumulatedRate
  rw [abs_le]
  constructor <;> nlinarith

/-- Normalized logarithmic band length and upper height tending zero
suffice for the actual κ primitive to tend to u²/2. -/
theorem accumulatedRate_limit_of_band (N : ℕ → ℕ) (d B : ℕ) (u : ℝ)
    (H : ℕ → ℝ) (hN : ∀ n, 1<N n) (hd : 3≤d)
    (hband : ∀ n, etaLower (N n) B ≤ H n)
    (hH : Tendsto H atTop (𝓝 0))
    (hlen : Tendsto (fun n => Real.log (H n/etaLower (N n) B)/Real.log ((N n):ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun n => accumulatedRate (N n) d B u (H n)) atTop (𝓝 (u^2/2)) := by
  let L : ℝ := u^2/2
  have hL : 0≤L := by dsimp [L]; positivity
  have hleading : Tendsto (fun n=>leadingBand (N n) B u (H n)) atTop (𝓝 L) := by
    simpa [leadingBand,L] using tendsto_const_nhds.mul hlen
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε/(2*(L+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨R,hR,hRdev⟩ := (Metric.continuousAt_iff.mp (ratio_continuousAt_zero d hd)) δ hδ
  have htop : ∀ᶠ n in atTop, H n < R :=
    hH.eventually (gt_mem_nhds hR)
  have hsmall : ∀ᶠ n in atTop, dist (leadingBand (N n) B u (H n)) L < ε/2 :=
    (Metric.tendsto_nhds.mp hleading) (ε/2) (by positivity)
  have hbounded : ∀ᶠ n in atTop, leadingBand (N n) B u (H n) < L+1 :=
    hleading.eventually (gt_mem_nhds (by linarith : L<L+1))
  filter_upwards [htop,hsmall,hbounded] with n htopn hs hn
  have he := accumulatedRate_band_error (N n) d B u (H n) δ (hN n) hd hδ.le (hband n)
    (fun x hx => by
      have hxpos := (etaLower_pos (N n) B (hN n)).trans_le hx.1
      have hxr : dist x (0:ℝ) < R := by
        rw [Real.dist_eq,sub_zero,abs_of_pos hxpos]
        exact hx.2.trans_lt htopn
      have hres := hRdev hxr
      rw [ratio_at_zero d hd,Real.dist_eq] at hres
      exact hres.le)
  have herr : δ*leadingBand (N n) B u (H n) ≤ ε/2 := by
    calc
      _ ≤ δ*(L+1) := mul_le_mul_of_nonneg_left hn.le hδ.le
      _ = _ := by
        dsimp [δ]
        field_simp [show L+1≠0 by positivity] <;> ring
  rw [Real.dist_eq] at hs ⊢
  calc
    _ = |(accumulatedRate (N n) d B u (H n)-leadingBand (N n) B u (H n))+
          (leadingBand (N n) B u (H n)-L)| := by
      congr 1
      ring
    _ ≤ |accumulatedRate (N n) d B u (H n)-leadingBand (N n) B u (H n)|+
          |leadingBand (N n) B u (H n)-L| := abs_add_le _ _
    _ < ε := by linarith [he.trans herr]

#print axioms kappa_at_zero
#print axioms rate_continuousAt
#print axioms accumulatedRate_deriv
#print axioms accumulatedRate_nonneg
#print axioms accumulatedRate_band_error
#print axioms accumulatedRate_limit_of_band

end Vu.DefectTransportCoefficient
