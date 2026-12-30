import scripts.DefectOrderedUpperBand
import scripts.DefectActualPotentialDeriv
import scripts.DefectActualMicroscopicTransfer
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

/-!
STATUS: source draft, not yet independently elaborated. Do not count as passing.

# Geometry-conditioned ordered determinant characteristic transport

The manuscript's intermediate-height switch ODE is genuinely on the
geometry-conditioned finite uniform simple graph law. We must NOT infer
an unconditional derivative bound just from total-variation closeness.
Use conditioned phases in the entire ODE and transfer the unconditional
characteristic only at endpoints by the exact finite bad-fiber bound.
-/
noncomputable section
open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Classical Topology ENNReal
namespace Vu.DefectGeometryConditionedBand
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger
  Vu.DefectActualPotentialDeriv Vu.DefectTransportCoefficient
  Vu.DefectOrderedUpperBand Vu.DefectLevyBridge Vu.DefectActualMicroscopicTransfer

/-- Conditional finite uniform average, and the exact fraction discarded. -/
def goodExpect {Ω : Type*} [Fintype Ω] (p : Ω→Prop) [Fintype {w // p w}]
    (f : Ω→ℂ) : ℂ :=
  𝔼 s : {w // p w}, f s.val

def badFraction {Ω : Type*} [Fintype Ω] (p : Ω→Prop) : ℝ :=
  (Fintype.card {w // ¬p w}:ℝ)/(Fintype.card Ω:ℝ)

theorem expect_norm_le_one {Ω : Type*} [Fintype Ω] (f : Ω→ℂ)
    (hf : ∀ w, ‖f w‖≤1) : ‖𝔼 w, f w‖≤1 := by
  classical
  by_cases h : Nonempty Ω
  · letI := h
    exact ((RCLike.norm_expect_le (K:=ℂ)).trans (Finset.expect_le_expect (fun w _ => hf w))).trans_eq
      (Fintype.expect_const (1:ℝ))
  · haveI : IsEmpty Ω := not_nonempty_iff.mp h
    simp [Fintype.expect_eq_sum_div_card]

theorem finite_good_expect_difference {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω→Prop) (f : Ω→ℂ) (hf : ∀ w, ‖f w‖≤1) :
    ‖(𝔼 w, f w)-goodExpect p f‖≤2*badFraction p := by
  classical
  let C : ℂ := Fintype.card Ω
  let G : ℂ := Fintype.card {w // p w}
  let B : ℂ := Fintype.card {w // ¬p w}
  have hc : C≠0 := by dsimp [C]; exact_mod_cast Fintype.card_ne_zero
  have hcardNat : Fintype.card {w // p w}+Fintype.card {w // ¬p w}=Fintype.card Ω := by
    rw [Fintype.card_subtype_compl p]
    have h := Fintype.card_subtype_le p
    omega
  have hcard : G+B=C := by dsimp [G,B,C]; exact_mod_cast hcardNat
  have hsplit : C*(𝔼 w, f w)=G*goodExpect p f+B*goodExpect (fun w=>¬p w) f := by
    dsimp [C,G,B,goodExpect]
    rw [Fintype.card_mul_expect f,
      Fintype.card_mul_expect (fun w : {w // p w}=>f w.val),
      Fintype.card_mul_expect (fun w : {w // ¬p w}=>f w.val)]
    exact (Fintype.sum_subtype_add_sum_subtype p f).symm
  have heq : (𝔼 w, f w)-goodExpect p f=
      (B/C)*(goodExpect (fun w=>¬p w) f-goodExpect p f) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hc).2
    linear_combination hsplit + goodExpect p f*hcard
  rw [heq,norm_mul]
  have hfrac : ‖B/C‖=badFraction p := by
    dsimp [B,C,badFraction]
    simp
  rw [hfrac]
  have hgood := expect_norm_le_one (fun w : {w // p w} => f w.val) (fun w => hf w.val)
  have hbad := expect_norm_le_one (fun w : {w // ¬p w} => f w.val) (fun w => hf w.val)
  have hbound : ‖goodExpect (fun w=>¬p w) f-goodExpect p f‖≤2 :=
    (norm_sub_le _ _).trans (by
      change ‖𝔼 w : {w // ¬p w}, f w.val‖+‖𝔼 w : {w // p w}, f w.val‖≤2
      exact (add_le_add hbad hgood).trans_eq (by norm_num))
  calc
    _ ≤ badFraction p*2 := mul_le_mul_of_nonneg_left hbound (by unfold badFraction;positivity)
    _ = _ := mul_comm _ _

theorem badFraction_graph_measure (N d : ℕ) (p : RegularGraph N d→Prop) :
    badFraction p=(regularGraphLaw N d).real {g | ¬p g} := by
  classical
  have hset : MeasurableSet {g : RegularGraph N d | ¬p g} := by trivial
  rw [measureReal_def]
  simp only [badFraction,finiteUniform,regularGraphLaw,Measure.smul_apply,
    Measure.finset_sum_apply,Measure.dirac_apply,smul_eq_mul,Set.indicator_apply,
    Pi.one_apply,Set.mem_setOf_eq]
  have hsum : (∑ g : RegularGraph N d, if ¬p g then (1:ENNReal) else 0)=
      (Fintype.card {g // ¬p g}:ENNReal) := by
    rw [Fintype.card_subtype (fun g=>¬p g),←Finset.sum_filter]
    simp
  rw [hsum,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  ring

theorem charAtHeight_eq_expect (N d : ℕ) [Nonempty (RegularGraph N d)] (u η : ℝ) :
    charAtHeight N d u η=𝔼 g, phase u (heightNormalized N d η g) := by
  rw [Vu.DefectActualPotentialDeriv.charAtHeight_eq_sum,Fintype.expect_eq_sum_div_card]
  simp only [graphWeight,measureReal_def,regularGraphLaw_singleton,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [←Finset.mul_sum,div_eq_mul_inv,mul_comm]

def conditionedChar (N d : ℕ) (p : RegularGraph N d→Prop) (u η : ℝ) : ℂ :=
  goodExpect p (fun g=>phase u (heightNormalized N d η g))

theorem conditionedChar_norm (N d : ℕ) (p : RegularGraph N d→Prop) (u η : ℝ) :
    ‖conditionedChar N d p u η‖≤1 :=
  expect_norm_le_one _ (fun g=>le_of_eq (phase_norm u (heightNormalized N d η g.val)))

theorem conditionedChar_difference (N d : ℕ) [Nonempty (RegularGraph N d)]
    (p : RegularGraph N d→Prop) (u η : ℝ) :
    ‖charAtHeight N d u η-conditionedChar N d p u η‖≤2*badFraction p := by
  rw [charAtHeight_eq_expect]
  exact finite_good_expect_difference p _ (fun g=>le_of_eq (phase_norm u (heightNormalized N d η g)))

/-- Exact derivative of the actual geometry-conditioned finite graph
phase, with no stochastic switching or asymptotic hypothesis. -/
theorem conditionedChar_deriv (N d : ℕ) (p : RegularGraph N d→Prop)
    (u η : ℝ) (hd : 3≤d) (hη : 0<η) :
    HasDerivAt (conditionedChar N d p u)
      ((u:ℂ)*Complex.I/(Real.sqrt (Real.log (N:ℝ)):ℂ) *
        goodExpect p (fun g=>(centeredLogDerivative N d η g:ℂ)*
          phase u (heightNormalized N d η g))) η := by
  let w : ℂ := (Fintype.card {g : RegularGraph N d // p g}:ℂ)⁻¹
  have hh := Vu.DefectSpectralLogDeriv.finite_phase_deriv
    (Finset.univ : Finset {g : RegularGraph N d // p g}) (fun _ => w)
    (fun g t => heightNormalized N d t g.val)
    (fun g => centeredLogDerivative N d η g.val/Real.sqrt (Real.log (N:ℝ)))
    η ((u:ℂ)*Complex.I) (fun g _ => heightNormalized_deriv N d g.val η hd hη)
  convert hh using 1
  · funext t
    simp only [conditionedChar,goodExpect,Fintype.expect_eq_sum_div_card,phase_eq_complex_exp]
    rw [←Finset.mul_sum,div_eq_mul_inv]
    dsimp [w]
    ring
  · simp only [goodExpect,Fintype.expect_eq_sum_div_card,phase_eq_complex_exp,Complex.ofReal_div,
      div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    dsimp [w]
    push_cast
    ring

/-- Convergence transfers from either endpoint family through a bounded
phase discrepancy, without comparing their derivatives. -/
theorem tendsto_of_small_difference (F G : ℕ→ℂ) (q : ℕ→ℝ) (z : ℂ)
    (hq : Tendsto q atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 z))
    (hbound : ∀ n, ‖F n-G n‖≤2*q n) : Tendsto F atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hq' := hq.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have hG' := (Metric.tendsto_nhds.mp hG) (ε/2) (by positivity)
  filter_upwards [hq',hG'] with n hn hg
  rw [dist_eq_norm] at hg ⊢
  calc
    _ = ‖F n-G n+(G n-z)‖ := by congr 1; ring
    _ ≤ ‖F n-G n‖+‖G n-z‖ := norm_add_le _ _
    _ < _ := by linarith [hbound n]

/-- Paper-matched graph-specific hypotheses: exact good graph subset,
vanishing bad fraction, conditioned finite-characteristic ODE, continuity
and integrated residual, and *unconditional* fixed-H coarse phase. -/
structure GeometryOrderedTransport (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] where
  good : (n : ℕ)→RegularGraph (N n) d→Prop
  bad_tends_zero : Tendsto (fun n => badFraction (good n)) atTop (𝓝 0)
  maxHeight : ℝ
  maxHeight_pos : 0<maxHeight
  residual : ℝ→ℝ→ℕ→ℝ→ℂ
  conditioned_ode : ∀ H,0<H→H≤maxHeight→∀ u : ℝ, ∀ᶠ n in atTop,
    ∀ η ∈ Icc (etaLower (N n) B) H,
      HasDerivAt (conditionedChar (N n) d (good n) u)
       (rate (N n) d u η • conditionedChar (N n) d (good n) u η+residual H u n η) η
  residual_continuous : ∀ H,0<H→H≤maxHeight→∀ u : ℝ, ∀ᶠ n in atTop,
    ContinuousOn (residual H u n) (Icc (etaLower (N n) B) H)
  residual_ordered_small : ∀ u : ℝ, ∀ ε>0, ∀ δ>0,
    ∃ H,0<H ∧ H≤maxHeight ∧ H<δ ∧ ∀ᶠ n in atTop,
      (∫ η in etaLower (N n) B..H, ‖residual H u n η‖)≤ε
  coarse_fixed_limit : ∀ H,0<H→H≤maxHeight→∀ u : ℝ,
    Tendsto (fun n => charAtHeight (N n) d u H) atTop (𝓝 1)

/-- Exact conditioned coarse endpoint obtained only by finite bad-fraction
and the genuinely unconditional compact-height theorem. -/
theorem GeometryOrderedTransport.coarse_conditioned_limit (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (L : GeometryOrderedTransport N d B) (H u : ℝ) (hH : 0<H) (hmax : H≤L.maxHeight) :
    Tendsto (fun n => conditionedChar (N n) d (L.good n) u H) atTop (𝓝 1) := by
  apply tendsto_of_small_difference _ _ _ _ L.bad_tends_zero
    (L.coarse_fixed_limit H hH hmax u)
  intro n
  rw [norm_sub_rev]
  exact conditionedChar_difference (N n) d (L.good n) u H

/-- Paper-matched smoothed limit from actual geometry-conditioned ordered
transport. All primitive and endpoint phase transfers are discharged. -/
theorem GeometryOrderedTransport.smoothed_limit (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop) (hd : 3≤d)
    (L : GeometryOrderedTransport N d B) (u : ℝ) :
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
      ‖conditionedChar (N n) d (L.good n) u (etaLower (N n) B)-
        (Real.exp (-accumulatedRate (N n) d B u H):ℂ)*conditionedChar (N n) d (L.good n) u H‖≤
        ∫ η in etaLower (N n) B..H, ‖L.residual H u n η‖ := by
    intro H hH hmax
    filter_upwards [fixed_upper_eventual_order N B H hN hNinf hH,
      L.conditioned_ode H hH hmax u,L.residual_continuous H hH hmax u] with n hb hn hc
    exact backward_complex_band _ _ hb (accumulatedRate (N n) d B u) (rate (N n) d u)
      (conditionedChar (N n) d (L.good n) u) (L.residual H u n)
      (fun x hx=>accumulatedRate_deriv (N n) d B u x (hN n) hd
        ((etaLower_pos (N n) B (hN n)).trans_le hx.1))
      hn hc (by simp [accumulatedRate])
      (fun x hx=>accumulatedRate_nonneg (N n) d B u x (hN n) hd hx.1)
  have Hlim := ordered_backward_limit
    (fun n => conditionedChar (N n) d (L.good n) u (etaLower (N n) B))
    (fun H n => conditionedChar (N n) d (L.good n) u H)
    (fun H n => accumulatedRate (N n) d B u H)
    (fun H n => ∫ η in etaLower (N n) B..H, ‖L.residual H u n η‖)
    L.maxHeight a (fun H hH hmax => L.coarse_conditioned_limit N d B H u hH hmax)
    hchoice hbound (fun H n => conditionedChar_norm (N n) d (L.good n) u H)
  have Hactual := tendsto_of_small_difference
    (fun n => charAtHeight (N n) d u (etaLower (N n) B))
    (fun n => conditionedChar (N n) d (L.good n) u (etaLower (N n) B))
    (fun n => badFraction (L.good n)) (Real.exp (-a):ℂ)
    L.bad_tends_zero Hlim (fun n => conditionedChar_difference (N n) d (L.good n) u (etaLower (N n) B))
  simpa only [charAtHeight_lower,neg_div,a] using Hactual


/-- Exact final magnitude implication on actual graph law, with the paper’s
conditioned ODE, compact unconditional coarse endpoint, and separate actual
gap/cap and mesoscopic-to-micro convergence assumptions. -/
theorem actual_magnitude_limit_from_conditioned_graph_inputs (N : ℕ → ℕ)
    (d B : ℕ) (Y : ℝ) [∀ n, Nonempty (RegularGraph (N n) d)]
    (hd : 3≤d) (hY : 0<Y) (hN : ∀ n, 1<N n) (hNinf : Tendsto N atTop atTop)
    (L : GeometryOrderedTransport N d B)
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


#print axioms finite_good_expect_difference
#print axioms badFraction_graph_measure
#print axioms charAtHeight_eq_expect
#print axioms conditionedChar_difference
#print axioms conditionedChar_deriv
#print axioms GeometryOrderedTransport.coarse_conditioned_limit
#print axioms GeometryOrderedTransport.smoothed_limit
#print axioms actual_magnitude_limit_from_conditioned_graph_inputs

end Vu.DefectGeometryConditionedBand
