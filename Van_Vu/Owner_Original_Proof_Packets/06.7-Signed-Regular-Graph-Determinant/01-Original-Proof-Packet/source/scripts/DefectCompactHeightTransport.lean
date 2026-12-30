import scripts.DefectActualSwitchTransportODE
import Mathlib.Tactic

/-! Exact first-order stationary compact-height transport bound.
Only the first weighted drift error and actual second increment moment
are needed; no microscopic variance identification is required. -/
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace Vu.DefectCompactHeightTransport
open Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE
  Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger
  Vu.DefectGeometryConditionedBand Vu.DefectActualRegularSwitchLaw

def firstRemainder (c x : ℝ) : ℂ :=
  phase c x-1-((c:ℂ)*Complex.I)*(x:ℂ)
def weightedFirstRemainder {Ω : Type*} [Fintype Ω] (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) : ℂ :=
  𝔼 w,phase c (X w)*firstRemainder c (increment τ X w)

theorem firstRemainder_bound (c x : ℝ) : ‖firstRemainder c x‖≤3*|c|^2*|x|^2 := by
  unfold firstRemainder phase
  have h : (c:ℂ)*Complex.I*(x:ℂ)=((c*x:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [h]
  simpa [abs_mul,mul_pow,mul_assoc] using global_phase_quadratic (c*x)

theorem weighted_first_stationary {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) :
    0=((c:ℂ)*Complex.I)*weightedLinear τ X c+weightedFirstRemainder τ X c := by
  rw [←finite_phase_stationarity τ X c]
  unfold weightedLinear weightedFirstRemainder
  rw [Finset.mul_expect,←Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro w _
  unfold firstRemainder
  ring

theorem weighted_first_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (τ : Ω≃Ω) (X : Ω→ℝ) (c : ℝ) :
    ‖weightedFirstRemainder τ X c‖≤(3*|c|^2)*(𝔼 w,|increment τ X w|^2) := by
  unfold weightedFirstRemainder
  calc
    _ ≤ 𝔼 w,‖phase c (X w)*firstRemainder c (increment τ X w)‖ := RCLike.norm_expect_le (K:=ℂ)
    _ ≤ 𝔼 w,(3*|c|^2)*|increment τ X w|^2 := by
      apply Finset.expect_le_expect
      intro w _
      rw [norm_mul,phase_norm,one_mul]
      exact firstRemainder_bound c _
    _ = _ := (Finset.mul_expect _ _ _).symm

def compactDriftError {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (u η : ℝ) : ℂ := switchDrift p q u η-driftK N d η*traceDrift p u η

theorem actual_compact_derivative_bound {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) [Nonempty (GoodProposal p)] (u η : ℝ)
    (hN : 1<N) (hd : 3≤d) (hη : 0<η) :
    ‖deriv (conditionedChar N d p u) η‖≤
      (‖phaseT N u‖*‖compactDriftError p q u η‖+
       (3*|phaseScale N u|^2)*(𝔼 s : GoodProposal p,
       |increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s|^2))/
       ‖driftK N d η‖ := by
  let rem := weightedFirstRemainder (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) (phaseScale N u)
  have hstat : 0=phaseT N u*switchDrift p q u η+rem :=
    weighted_first_stationary (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) (phaseScale N u)
  have hder : deriv (conditionedChar N d p u) η=phaseT N u*traceDrift p u η := by
    rw [(conditionedChar_deriv N d p u η hd hη).deriv]
    unfold phaseT phaseScale traceDrift
    push_cast
    ring
  have hk := driftK_ne_zero N d η (Nat.zero_lt_one.trans hN) hd hη
  have he : driftK N d η*deriv (conditionedChar N d p u) η=
      -(phaseT N u*compactDriftError p q u η+rem) := by
    rw [hder]
    unfold compactDriftError
    linear_combination -hstat
  have hnorm := congrArg norm he
  rw [norm_mul,norm_neg] at hnorm
  apply (le_div_iff₀ (norm_pos_iff.mpr hk)).2
  calc
    _ = ‖driftK N d η‖*‖deriv (conditionedChar N d p u) η‖ := by ring
    _ = _ := hnorm
    _ ≤ ‖phaseT N u*compactDriftError p q u η‖+‖rem‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add_left (weighted_first_bound (goodSwitchEquiv p q)
        (fun w=>centeredX η (graphOf w.val)) (phaseScale N u)) _
/-- Move a characteristic limit from high height to any fixed lower
positive height using uniform small actual derivative bounds. -/
theorem compact_height_transfer (H H₀ : ℝ) (hH : H≤H₀)
    (φ : ℕ→ℝ→ℂ) (e : ℕ→ℝ)
    (hderiv : ∀ᶠ n in atTop,∀ η∈Set.Icc H H₀,DifferentiableAt ℝ (φ n) η)
    (hbound : ∀ᶠ n in atTop,∀ η∈Set.Icc H H₀,‖deriv (φ n) η‖≤e n)
    (he : Tendsto e atTop (𝓝 0))
    (hstart : Tendsto (fun n=>φ n H₀) atTop (𝓝 1)) :
    Tendsto (fun n=>φ n H) atTop (𝓝 1) := by
  have hx : ∀ᶠ n in atTop,‖φ n H-φ n H₀‖≤e n*(H₀-H) := by
    filter_upwards [hderiv,hbound] with n hn hbn
    rw [norm_sub_rev]
    apply norm_image_sub_le_of_norm_deriv_le_segment'
      (fun η hη=>(hn η hη).hasDerivAt.hasDerivWithinAt)
      (fun η hη=>hbn η (Set.Ico_subset_Icc_self hη))
      H₀ ⟨hH,le_rfl⟩
  have he' : Tendsto (fun n=>e n*(H₀-H)) atTop (𝓝 0) := by simpa using he.mul_const (H₀-H)
  have hd : Tendsto (fun n=>φ n H-φ n H₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hx he')
  simpa using hd.add hstart

#print axioms compact_height_transfer
#print axioms firstRemainder_bound
#print axioms weighted_first_stationary
#print axioms weighted_first_bound
#print axioms actual_compact_derivative_bound
end Vu.DefectCompactHeightTransport
