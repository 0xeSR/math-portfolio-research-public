import scripts.DefectActualRegularSwitchLaw
import scripts.DefectGeometryConditionedBand
import Vu.DefectCharacteristicAlgebra
import Mathlib.Tactic

/-!
STATUS: source draft, not yet independently elaborated. Do not count as passing.

# Actual marked-switch characteristic ODE with literal residual

The precise weighted drift and variance defects are concrete finite graph
expectations, not hypothesis names concealing a limiting theorem. Exact
stationarity proves the conditioned characteristic ODE with a residual
whose norm is bounded by these actual moment errors and the cubic
switch-increment moment. Their asymptotic estimates remain independent
obligations of the novel mesoscopic cavity analysis.
-/
noncomputable section
open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Classical Topology
namespace Vu.DefectActualSwitchTransportODE
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger
  Vu.DefectActualPotentialDeriv Vu.DefectGeometryConditionedBand
  Vu.DefectActualRegularSwitchLaw Vu.DefectReversiblePhaseStationarity
  Vu.DefectTransportCoefficient

def phaseScale (N : ℕ) (u : ℝ) : ℝ := u/Real.sqrt (Real.log (N:ℝ))

def centeredX {N d : ℕ} (η : ℝ) (g : RegularGraph N d) : ℝ :=
  smoothedLogDet g η-(N:ℝ)*mckayPotential d η

def phaseT (N : ℕ) (u : ℝ) : ℂ := (phaseScale N u:ℂ)*Complex.I

def phaseV (N : ℕ) (u : ℝ) : ℂ := (phaseScale N u:ℂ)^2

def driftK (N d : ℕ) (η : ℝ) : ℂ := (kappa d η:ℂ)/(2*(N:ℂ))

def varianceB (N d : ℕ) (η : ℝ) : ℂ := (kappa0 d:ℂ)/((N:ℂ)*(η:ℂ))

def traceDrift {N d : ℕ} (p : RegularGraph N d→Prop) (u η : ℝ) : ℂ :=
  goodExpect p (fun g => (centeredLogDerivative N d η g:ℂ)*
    Vu.DefectLevyBridge.phase u (heightNormalized N d η g))

def switchDrift {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ :=
  weightedLinear (goodSwitchEquiv p q) (fun s=>centeredX η (graphOf s.val)) (phaseScale N u)

def switchVariance {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ :=
  weightedQuadratic (goodSwitchEquiv p q) (fun s=>centeredX η (graphOf s.val)) (phaseScale N u)

def switchRemainder {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ :=
  weightedRemainder (goodSwitchEquiv p q) (fun s=>centeredX η (graphOf s.val)) (phaseScale N u)

/-- Exactly the weighted drift error after the alternate-matching
half-variance correction. -/
def driftError {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ :=
  switchDrift p q u η-(driftK N d η*traceDrift p u η-
    phaseT N u*varianceB N d η*conditionedChar N d p u η/4)

def varianceError {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ :=
  switchVariance p q u η-varianceB N d η*conditionedChar N d p u η

/-- Exact finite stochastic residual, no approximation here. -/
def transportResidual {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ :=
  -(phaseT N u*driftError p q u η-phaseV N u/2*varianceError p q u η+
    switchRemainder p q u η)/driftK N d η

theorem phase_weight_exact {N d : ℕ} (g : RegularGraph N d) (u η : ℝ) :
    Vu.DefectReversiblePhaseStationarity.phase (phaseScale N u) (centeredX η g)=
      Vu.DefectLevyBridge.phase u (heightNormalized N d η g) := by
  unfold Vu.DefectReversiblePhaseStationarity.phase Vu.DefectLevyBridge.phase
    phaseScale centeredX heightNormalized
  congr 1
  push_cast
  ring

theorem actual_centered_switch_increment {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) (η : ℝ) (s : GoodProposal p) :
    increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s=
      smoothedLogDet (graphOf (goodSwitchEquiv p q s).val) η-
        smoothedLogDet (graphOf s.val) η := by
  unfold increment centeredX
  ring

theorem phaseT_sq (N : ℕ) (u : ℝ) : (phaseT N u)^2= -phaseV N u := by
  unfold phaseT phaseV
  rw [mul_pow,Complex.I_sq]
  ring

theorem phaseV_eq (N : ℕ) (u : ℝ) (hN : 1<N) :
    phaseV N u=((u^2/Real.log (N:ℝ):ℝ):ℂ) := by
  have hN' : (1:ℝ)<N := by exact_mod_cast hN
  have hlog := (Real.log_pos hN').le
  unfold phaseV phaseScale
  rw [←Complex.ofReal_pow,div_pow,Real.sq_sqrt hlog]

theorem driftK_ne_zero (N d : ℕ) (η : ℝ) (hN : 0<N) (hd : 3≤d) (hη : 0<η) :
    driftK N d η≠0 := by
  have hK : kappa d η≠0 := (kappa_pos d η hd hη.le).ne'
  have hN' : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr hK) (mul_ne_zero (by norm_num) hN')

theorem exact_rate_product (N d : ℕ) (u η : ℝ) (hN : 1<N) (hd : 3≤d) (hη : 0<η) :
    driftK N d η*(rate N d u η:ℂ)=phaseV N u*varianceB N d η/4 := by
  have hNreal : (1:ℝ)<N := by exact_mod_cast hN
  have hM : (N:ℝ)≠0 := by linarith
  have hL : Real.log (N:ℝ)≠0 := (Real.log_pos hNreal).ne'
  have hK := (kappa_pos d η hd hη.le).ne'
  have hr : (kappa d η / (2*(N:ℝ))) * rate N d u η =
      (u^2/Real.log (N:ℝ))*(kappa0 d / ((N:ℝ)*η))/4 := by
    unfold rate
    field_simp [hM,hL,hK,hη.ne']; ring
  rw [phaseV_eq N u hN]
  simpa only [driftK,varianceB, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg Complex.ofReal hr

/-- Actual geometry-conditioned finite graph characteristic derivative
with exactly the weighted drift/variance residual from the stationary
switch. This identity makes no stochastic error-smallness assumption. -/
theorem actual_switch_transport_ode {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) [Nonempty (GoodProposal p)]
    (u η : ℝ) (hN : 1<N) (hd : 3≤d) (hη : 0<η) :
    HasDerivAt (conditionedChar N d p u)
      (rate N d u η • conditionedChar N d p u η+transportResidual p q u η) η := by
  let t := phaseT N u
  let v := phaseV N u
  let k := driftK N d η
  let b := varianceB N d η
  let φ := conditionedChar N d p u η
  let Dx := traceDrift p u η
  let Δ1 := switchDrift p q u η
  let Δ2 := switchVariance p q u η
  let e1 := driftError p q u η
  let e2 := varianceError p q u η
  let e3 := switchRemainder p q u η
  let Dφ := t*Dx
  have hd1 : Δ1=k*Dx-t*b*φ/4+e1 := by dsimp [Δ1,k,Dx,t,b,φ,e1,driftError];ring
  have hd2 : Δ2=b*φ+e2 := by dsimp [Δ2,b,φ,e2,varianceError];ring
  have hs : 0=t*Δ1-v/2*Δ2+e3 :=
    good_switch_phase_stationarity p q (centeredX η) (phaseScale N u)
  have H := Vu.DefectCharacteristicAlgebra.characteristic_stationarity
    t v k b φ Dφ Dx Δ1 Δ2 e1 e2 e3 (phaseT_sq N u) rfl hd1 hd2 hs
  have hk : k≠0 := driftK_ne_zero N d η (Nat.zero_lt_one.trans hN) hd hη
  have hr : k*(rate N d u η:ℂ)=v*b/4 := exact_rate_product N d u η hN hd hη
  have hsolve : Dφ=rate N d u η • φ+transportResidual p q u η := by
    apply mul_left_cancel₀ hk
    rw [H,mul_add,Complex.real_smul,←mul_assoc,hr]
    change v*b*φ/4-(t*e1-v/2*e2+e3)=
       v*b/4*φ+k*(-(t*e1-v/2*e2+e3)/k)
    field_simp [hk]; ring
  rw [←hsolve]
  have Hder := conditionedChar_deriv N d p u η hd hη
  convert Hder using 1
  unfold Dφ t Dx phaseT phaseScale traceDrift
  push_cast
  ring

/-- Quantitative residual bound in terms of the exact three stochastic
moment errors. No derivative difference between conditioned and full
laws is used. -/
theorem actual_transport_residual_bound {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) [Nonempty (GoodProposal p)]
    (u η : ℝ) (_hN : 1<N) (_hd : 3≤d) (_hη : 0<η) :
    ‖transportResidual p q u η‖≤
      (‖phaseT N u‖*‖driftError p q u η‖+
        ‖phaseV N u/2‖*‖varianceError p q u η‖+
        (4*|phaseScale N u|^3)*(𝔼 s : GoodProposal p,
          |increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s|^3))/
       ‖driftK N d η‖ := by
  have h3 := weightedRemainder_bound (goodSwitchEquiv p q)
    (fun s=>centeredX η (graphOf s.val)) (phaseScale N u)
  unfold transportResidual
  rw [norm_div,norm_neg]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖phaseT N u*driftError p q u η-phaseV N u/2*varianceError p q u η‖+
        ‖switchRemainder p q u η‖ := norm_add_le _ _
    _ ≤ ‖phaseT N u*driftError p q u η‖+
        ‖phaseV N u/2*varianceError p q u η‖+‖switchRemainder p q u η‖ := by
      linarith [norm_sub_le (phaseT N u*driftError p q u η)
        (phaseV N u/2*varianceError p q u η)]
    _ ≤ _ := by
      rw [norm_mul,norm_mul]
      exact add_le_add_left h3 _

/-- Explicit nonnegative pointwise error envelope from the actual weighted
switch errors. This is the integrand bounded in Part IV of the paper. -/
def residualErrorBound {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) (u η : ℝ) : ℝ :=
  (‖phaseT N u‖*‖driftError p q u η‖+
    ‖phaseV N u/2‖*‖varianceError p q u η‖+
    (4*|phaseScale N u|^3)*(𝔼 s : GoodProposal p,
      |increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s|^3))/
    ‖driftK N d η‖

theorem nonempty_goodProposal {N d : ℕ} (p : RegularGraph N d→Prop)
    [Nonempty {g // p g}] (hN : 0<N) (hd : 0<d) : Nonempty (GoodProposal p) := by
  apply Fintype.card_pos_iff.mp
  rw [goodProposal_card]
  positivity

theorem goodProposal_eventually_nonempty (N : ℕ→ℕ) (d : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] (hN : ∀ n,0<N n) (hd : 0<d)
    (good : (n : ℕ)→RegularGraph (N n) d→Prop)
    (hbad : Tendsto (fun n=>badFraction (good n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Nonempty (GoodProposal (good n)) := by
  filter_upwards [hbad.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  have hg : Nonempty {g // good n g} := by
    by_contra hg'
    haveI : IsEmpty {g // good n g} := not_nonempty_iff.mp hg'
    have hc : (Fintype.card (RegularGraph (N n) d):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    have hfrac : badFraction (good n)=1 := by
      unfold badFraction
      rw [Fintype.card_subtype_compl]
      simp [hc]
    rw [hfrac] at hn
    exact (lt_irrefl _ hn)
  letI := hg
  exact nonempty_goodProposal (good n) (hN n) hd

/-- The actual graph-specific remaining transport inputs are now precisely
geometry bad fraction, integrated literal drift/variance/third-moment
errors, and unconditioned fixed-height coarse phase. No ODE input. -/
structure ActualSwitchTransportInputs (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] where
  good : (n : ℕ)→RegularGraph (N n) d→Prop
  proposalFilter : (n : ℕ)→Proposal (N n) d→Prop
  bad_tends_zero : Tendsto (fun n=>badFraction (good n)) atTop (𝓝 0)
  maxHeight : ℝ
  maxHeight_pos : (0:ℝ) < maxHeight
  residual_continuity : ∀ H : ℝ,0<H→H ≤ maxHeight→∀ u : ℝ, ∀ᶠ n in atTop,
    ContinuousOn (transportResidual (good n) (proposalFilter n) u) (Icc (etaLower (N n) B) H)
  error_integrable : ∀ H : ℝ,0<H→H ≤ maxHeight→∀ u : ℝ, ∀ᶠ n in atTop,
    IntervalIntegrable (residualErrorBound (good n) (proposalFilter n) u) volume (etaLower (N n) B) H
  integrated_error_ordered_small : ∀ u : ℝ,∀ ε : ℝ, ε>0→∀ δ : ℝ, δ>0→
    ∃ H : ℝ,0<H ∧ H ≤ maxHeight ∧ H<δ ∧ ∀ᶠ n in atTop,
      (∫ η in etaLower (N n) B..H,residualErrorBound (good n) (proposalFilter n) u η)≤ε
  coarse_fixed_limit : ∀ H : ℝ,0<H→H ≤ maxHeight→∀ u : ℝ,
     Tendsto (fun n=>charAtHeight (N n) d u H) atTop (𝓝 1)

def ActualSwitchTransportInputs.toGeometryOrderedTransport (N : ℕ→ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop) (hd : 3≤d)
    (L : ActualSwitchTransportInputs N d B) : GeometryOrderedTransport N d B where
  good := L.good
  bad_tends_zero := L.bad_tends_zero
  maxHeight := L.maxHeight
  maxHeight_pos := L.maxHeight_pos
  residual := fun _ u n η=>transportResidual (L.good n) (L.proposalFilter n) u η
  conditioned_ode := by
    intro H hH hmax u
    filter_upwards [goodProposal_eventually_nonempty N d
      (fun n=>Nat.zero_lt_one.trans (hN n)) (by omega) L.good L.bad_tends_zero] with n hn
    letI := hn
    intro η hη
    exact actual_switch_transport_ode (L.good n) (L.proposalFilter n) u η (hN n) hd
      ((etaLower_pos (N n) B (hN n)).trans_le hη.1)
  residual_continuous := L.residual_continuity
  residual_ordered_small := by
    intro u ε hε δ hδ
    obtain ⟨H,hH,hmax,hHR,hE⟩ := L.integrated_error_ordered_small u ε hε δ hδ
    refine ⟨H,hH,hmax,hHR,?_⟩
    filter_upwards [hE,L.residual_continuity H hH hmax u,
      L.error_integrable H hH hmax u,
      Vu.DefectOrderedUpperBand.fixed_upper_eventual_order N B H hN hNinf hH,
      goodProposal_eventually_nonempty N d (fun n=>Nat.zero_lt_one.trans (hN n))
        (by omega) L.good L.bad_tends_zero] with n hn hc hi hb hg
    letI := hg
    have hbound := intervalIntegral.integral_mono_on hb (hc.norm.intervalIntegrable_of_Icc hb) hi
      (fun η hη=>actual_transport_residual_bound (L.good n) (L.proposalFilter n) u η (hN n) hd
        ((etaLower_pos (N n) B (hN n)).trans_le hη.1))
    exact hbound.trans hn
  coarse_fixed_limit := L.coarse_fixed_limit

#print axioms phase_weight_exact
#print axioms actual_centered_switch_increment
#print axioms phaseV_eq
#print axioms exact_rate_product
#print axioms actual_switch_transport_ode
#print axioms actual_transport_residual_bound
#print axioms goodProposal_eventually_nonempty
#print axioms ActualSwitchTransportInputs.toGeometryOrderedTransport

end Vu.DefectActualSwitchTransportODE
