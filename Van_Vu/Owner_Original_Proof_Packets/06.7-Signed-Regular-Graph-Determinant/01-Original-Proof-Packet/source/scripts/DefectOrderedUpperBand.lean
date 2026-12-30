import scripts.DefectTransportCoefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
Kernel replay: Lean 4.19 clean exit 0, all printed declarations standard axioms. This unconditional ODE interface is stronger than the paper's geometry-conditioned ODE; the separate conditioned-band bridge addresses that distinction.

# Ordered fixed-upper-height characteristic transport

This is the exact alternative interface matching the shorter compact
coarse endpoint: take N→∞ at each fixed positive H, then H↓0.
It does not assume the coarse phase is already concentrated at a fixed
logarithmic shrinking height. Graph stochastic ODE, integrated residual,
and coarse phase limits remain explicit.
-/

noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology Classical
namespace Vu.DefectOrderedUpperBand
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger
  Vu.DefectTransportCoefficient Vu.DefectLevyBridge

/-- Choose a sufficiently small height with simultaneous eventual
exponent and perturbation accuracy; no interchanging of limits. -/
theorem ordered_backward_limit
    (F : ℕ→ℂ) (G : ℝ→ℕ→ℂ) (A err : ℝ→ℕ→ℝ) (Hmax a : ℝ)
    (hG : ∀ H, 0<H → H≤Hmax → Tendsto (G H) atTop (𝓝 1))
    (hchoice : ∀ ε>0, ∃ H, 0<H ∧ H≤Hmax ∧
      ∀ᶠ n in atTop, |A H n-a|≤ε ∧ err H n≤ε)
    (hbound : ∀ H, 0<H→H≤Hmax→∀ᶠ n in atTop,
      ‖F n-(Real.exp (-A H n):ℂ)*G H n‖≤err H n)
    (hGn : ∀ H n, ‖G H n‖≤1) :
    Tendsto F atTop (𝓝 (Real.exp (-a):ℂ)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have heC : ContinuousAt (fun t : ℝ => Real.exp (-t)) a := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp heC)
    (ε/3) (by positivity)
  let z : ℝ := min (δ/2) (ε/3)
  have hz : 0<z := lt_min (by positivity) (by positivity)
  obtain ⟨H,hH,hmax,hch⟩ := hchoice z hz
  have hg := (Metric.tendsto_nhds.mp (hG H hH hmax))
    (ε/(3*Real.exp (-a))) (by positivity)
  filter_upwards [hch,hbound H hH hmax,hg] with n hn hb hgn
  have hdist : dist (A H n) a < δ := by
    rw [Real.dist_eq]
    exact hn.1.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hexp : |Real.exp (-A H n)-Real.exp (-a)|<ε/3 := by
    simpa [Real.dist_eq] using hd hdist
  have hmul : Real.exp (-a)*‖G H n-1‖<ε/3 := by
    rw [dist_eq_norm] at hgn
    calc
      _ < Real.exp (-a)*(ε/(3*Real.exp (-a))) :=
        mul_lt_mul_of_pos_left hgn (Real.exp_pos _)
      _ = _ := by field_simp [(Real.exp_pos (-a)).ne']; ring
  have hbase : ‖(Real.exp (-A H n):ℂ)*G H n-(Real.exp (-a):ℂ)‖<2*ε/3 := by
    calc
      _ = ‖((Real.exp (-A H n):ℂ)-(Real.exp (-a):ℂ))*G H n+
          (Real.exp (-a):ℂ)*(G H n-1)‖ := by congr 1; ring
      _ ≤ ‖((Real.exp (-A H n):ℂ)-(Real.exp (-a):ℂ))*G H n‖+
          ‖(Real.exp (-a):ℂ)*(G H n-1)‖ := norm_add_le _ _
      _ < _ := by
        simp only [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        have hh := mul_le_mul_of_nonneg_left (hGn H n)
          (abs_nonneg (Real.exp (-A H n)-Real.exp (-a)))
        rw [mul_one] at hh
        linarith
  rw [dist_eq_norm]
  calc
    _ = ‖(F n-(Real.exp (-A H n):ℂ)*G H n)+
          ((Real.exp (-A H n):ℂ)*G H n-(Real.exp (-a):ℂ))‖ := by congr 1; ring
    _ ≤ ‖F n-(Real.exp (-A H n):ℂ)*G H n‖+
        ‖(Real.exp (-A H n):ℂ)*G H n-(Real.exp (-a):ℂ)‖ := norm_add_le _ _
    _ < ε := by linarith [hb.trans hn.2, min_le_right (δ/2) (ε/3)]

theorem fixed_log_length (N B : ℕ) (H : ℝ) (hN : 1<N) (hH : 0<H) :
    Real.log (H/etaLower N B)/Real.log (N:ℝ)=
      1-(B:ℝ)*(Real.log (Real.log (N:ℝ))/Real.log (N:ℝ))+
        Real.log H/Real.log (N:ℝ) := by
  have hN' : (1:ℝ)<N := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by linarith
  have hlog := Real.log_pos hN'
  unfold etaLower
  rw [Real.log_div (ne_of_gt hH) (ne_of_gt (div_pos (pow_pos hlog _) hn)),
    Real.log_div (ne_of_gt (pow_pos hlog _)) (ne_of_gt hn), Real.log_pow]
  field_simp [ne_of_gt hlog]; ring

theorem fixed_log_length_tendsto (N : ℕ→ℕ) (B : ℕ) (H : ℝ)
    (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop) (hH : 0<H) :
    Tendsto (fun n => Real.log (H/etaLower (N n) B)/Real.log ((N n):ℝ)) atTop (𝓝 1) := by
  have hnreal : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNinf
  have hll := Vu.DefectTransportLimit.loglog_div_log_tendsto_zero.comp hnreal
  have hconst : Tendsto (fun n => Real.log H/Real.log ((N n):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hnreal)
  have Hlim : Tendsto (fun n => 1-(B:ℝ)*(Real.log (Real.log ((N n):ℝ))/Real.log ((N n):ℝ))+
        Real.log H/Real.log ((N n):ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hll)).add hconst
  exact Hlim.congr' (Eventually.of_forall (fun n => (fixed_log_length (N n) B H (hN n) hH).symm))

theorem fixed_upper_eventual_order (N : ℕ→ℕ) (B : ℕ) (H : ℝ)
    (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop) (hH : 0<H) :
    ∀ᶠ n in atTop, etaLower (N n) B≤H := by
  have he := (fixed_log_length_tendsto N B H hN hNinf hH).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [he] with n hn
  have hn' : (1:ℝ)<N n := by exact_mod_cast hN n
  have hlog := Real.log_pos hn'
  have hlo := etaLower_pos (N n) B (hN n)
  have hp : 0<Real.log (H/etaLower (N n) B) := (div_pos_iff_of_pos_right hlog).1 hn
  have Hlt := (Real.log_pos_iff (div_pos hH hlo).le).1 hp
  exact le_of_lt (by simpa using (lt_div_iff₀ hlo).1 Hlt)

structure OrderedGraphTransport (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] where
  maxHeight : ℝ
  maxHeight_pos : 0<maxHeight
  residual : ℝ→ℝ→ℕ→ℝ→ℂ  -- H, u, index, eta
  actual_ode : ∀ H,0<H→H≤maxHeight→∀ u : ℝ, ∀ᶠ n in atTop,
    ∀ η ∈ Icc (etaLower (N n) B) H,
      HasDerivAt (charAtHeight (N n) d u)
        (rate (N n) d u η • charAtHeight (N n) d u η+residual H u n η) η
  residual_continuous : ∀ H,0<H→H≤maxHeight→∀ u : ℝ, ∀ᶠ n in atTop,
    ContinuousOn (residual H u n) (Icc (etaLower (N n) B) H)
  /-- Arbitrarily small fixed upper heights give arbitrarily small
  eventual integrated forcing; not a uniform shrinking-height premise. -/
  residual_ordered_small : ∀ u : ℝ, ∀ ε>0, ∀ δ>0,
    ∃ H,0<H ∧ H≤maxHeight ∧ H<δ ∧ ∀ᶠ n in atTop,
      (∫ η in etaLower (N n) B..H, ‖residual H u n η‖)≤ε
  coarse_fixed_limit : ∀ H,0<H→H≤maxHeight→∀ u : ℝ,
    Tendsto (fun n => charAtHeight (N n) d u H) atTop (𝓝 1)

/-- Exact graph model smoothed limit from ordered fixed-height transport;
deterministic primitive estimates and bounded characteristic phases
are discharged here. -/
theorem OrderedGraphTransport.smoothed_limit (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop) (hd : 3≤d)
    (L : OrderedGraphTransport N d B) (u : ℝ) :
    Tendsto (fun n => charFun (smoothLaw (N n) d B : Measure ℝ) u) atTop
      (𝓝 (Real.exp (-(u^2)/2) : ℂ)) := by
  let a : ℝ := u^2/2
  have ha : 0≤a := by dsimp [a]; positivity
  have hchoice : ∀ ε>0, ∃ H, 0<H ∧ H≤L.maxHeight ∧ ∀ᶠ n in atTop,
      |accumulatedRate (N n) d B u H-a|≤ε ∧
      (∫ η in etaLower (N n) B..H, ‖L.residual H u n η‖)≤ε := by
    intro ε hε
    let δ : ℝ := ε/(2*(a+1))
    have hδ : 0<δ := by dsimp [δ]; positivity
    obtain ⟨R,hR,hRdev⟩ := (Metric.continuousAt_iff.mp (ratio_continuousAt_zero d hd)) δ hδ
    obtain ⟨H,hH,hmax,hHR,herr⟩ := L.residual_ordered_small u ε hε R hR
    refine ⟨H,hH,hmax,?_⟩
    have hb := fixed_upper_eventual_order N B H hN hNinf hH
    have hlead : Tendsto (fun n => leadingBand (N n) B u H) atTop (𝓝 a) := by
      simpa [leadingBand,a] using
        tendsto_const_nhds.mul (fixed_log_length_tendsto N B H hN hNinf hH)
    have hs := (Metric.tendsto_nhds.mp hlead) (ε/2) (by positivity)
    have hbig := hlead.eventually (gt_mem_nhds (show a<a+1 by linarith))
    filter_upwards [herr,hb,hs,hbig] with n hen hbn hsn hbn'
    refine ⟨?_,hen⟩
    have Herror := accumulatedRate_band_error (N n) d B u H δ (hN n) hd hδ.le hbn
      (fun x hx => by
        have hp := (etaLower_pos (N n) B (hN n)).trans_le hx.1
        have hxr : dist x (0:ℝ)<R := by rw [Real.dist_eq,sub_zero,abs_of_pos hp]; exact hx.2.trans_lt hHR
        have Hdev := hRdev hxr
        rw [ratio_at_zero d hd,Real.dist_eq] at Hdev
        exact Hdev.le)
    have hsmall : δ*leadingBand (N n) B u H≤ε/2 := by
      calc
        _ ≤ δ*(a+1) := mul_le_mul_of_nonneg_left hbn'.le hδ.le
        _ = _ := by dsimp [δ]; field_simp [show a+1≠0 by positivity]; ring
    rw [Real.dist_eq] at hsn
    calc
      _ = |(accumulatedRate (N n) d B u H-leadingBand (N n) B u H)+
        (leadingBand (N n) B u H-a)| := by congr 1; ring
      _ ≤ |accumulatedRate (N n) d B u H-leadingBand (N n) B u H|+
        |leadingBand (N n) B u H-a| := abs_add_le _ _
      _ ≤ ε := by linarith [Herror.trans hsmall]
  have hbound : ∀ H,0<H→H≤L.maxHeight→∀ᶠ n in atTop,
      ‖charAtHeight (N n) d u (etaLower (N n) B)-
        (Real.exp (-accumulatedRate (N n) d B u H):ℂ)*charAtHeight (N n) d u H‖≤
        ∫ η in etaLower (N n) B..H, ‖L.residual H u n η‖ := by
    intro H hH hmax
    filter_upwards [fixed_upper_eventual_order N B H hN hNinf hH,
      L.actual_ode H hH hmax u,L.residual_continuous H hH hmax u] with n hb hn hc
    exact backward_complex_band _ _ hb (accumulatedRate (N n) d B u) (rate (N n) d u)
      (charAtHeight (N n) d u) (L.residual H u n)
      (fun x hx=>accumulatedRate_deriv (N n) d B u x (hN n) hd
        ((etaLower_pos (N n) B (hN n)).trans_le hx.1))
      hn hc (by simp [accumulatedRate])
      (fun x hx=>accumulatedRate_nonneg (N n) d B u x (hN n) hd hx.1)
  have Hlim := ordered_backward_limit
    (fun n => charAtHeight (N n) d u (etaLower (N n) B))
    (fun H n => charAtHeight (N n) d u H)
    (fun H n => accumulatedRate (N n) d B u H)
    (fun H n => ∫ η in etaLower (N n) B..H, ‖L.residual H u n η‖)
    L.maxHeight a (fun H hH hmax => L.coarse_fixed_limit H hH hmax u)
    hchoice hbound (fun H n => norm_charFun_le_one u)
  simpa only [charAtHeight_lower,neg_div,a] using Hlim

#print axioms ordered_backward_limit
#print axioms fixed_log_length_tendsto
#print axioms OrderedGraphTransport.smoothed_limit

end Vu.DefectOrderedUpperBand
