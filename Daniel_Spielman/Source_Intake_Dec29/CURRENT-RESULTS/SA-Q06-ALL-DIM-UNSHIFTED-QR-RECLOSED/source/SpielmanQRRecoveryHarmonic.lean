import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
open MeasureTheory Set Finset
open scoped ENNReal NNReal
namespace QRRecovery
noncomputable section
variable {Ω:Type*} [MeasurableSpace Ω]
theorem harmonic_ennreal_top (K:ℝ≥0) (hK:K≠0) :
    (∑' n:ℕ, (K:ℝ≥0∞)/(n+1))=⊤ := by
  by_contra hn
  let f : ℕ → ℝ≥0 := fun n => K/(n+1)
  have he (n:ℕ) : (f n:ℝ≥0∞) = (K:ℝ≥0∞)/(n+1) := by
    dsimp [f]
    rw [ENNReal.coe_div (by positivity)]
    push_cast
    rfl
  have hn' : (∑' n:ℕ, (f n:ℝ≥0∞)) ≠ ⊤ := by
    simpa only [he] using hn
  have hs := (ENNReal.tsum_coe_ne_top_iff_summable (f:=f)).mp hn'
  have hr : Summable (fun n:ℕ => (K:ℝ)/((n:ℝ)+1)) :=
    NNReal.summable_coe.mpr hs
  have hr' : Summable (fun n:ℕ => (K:ℝ)*(1/((n:ℝ)+1))) := by simpa [div_eq_mul_inv] using hr
  have hkReal : (K:ℝ)≠0 := by exact_mod_cast hK
  have hh := (summable_mul_left_iff hkReal).mp hr'
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hh

/-- Sum-of-survival-indicators definition includes infinite stopping times. -/
theorem harmonic_events_infinite (μ:Measure Ω) (S:ℕ→Set Ω)
    (hS:∀n,MeasurableSet (S n)) (K:ℝ≥0) (hK:K≠0)
    (ht:∀n:ℕ,(K:ℝ≥0∞)/(n+1)≤μ (S n)) :
    (∫⁻ x,∑' n:ℕ,(S n).indicator (fun _ : Ω => (1:ℝ≥0∞)) x ∂μ)=⊤ := by
  have hi(n:ℕ):Measurable ((S n).indicator (fun _ : Ω => (1:ℝ≥0∞))):=
    (measurable_const : Measurable (fun _ : Ω => (1:ℝ≥0∞))).indicator (hS n)
  apply top_unique
  calc
    ⊤=(∑' n:ℕ,(K:ℝ≥0∞)/(n+1)):=(harmonic_ennreal_top K hK).symm
    _≤∑' n:ℕ,μ (S n):=ENNReal.tsum_le_tsum ht
    _=∑' n:ℕ,∫⁻ x,(S n).indicator (fun _ : Ω => (1:ℝ≥0∞)) x ∂μ:=by
      apply tsum_congr
      intro n
      rw [lintegral_indicator (hS n),lintegral_const,one_mul,Measure.restrict_apply_univ]
    _=∫⁻ x,∑' n,(S n).indicator (fun _ : Ω => (1:ℝ≥0∞)) x ∂μ:=(lintegral_tsum (fun n=>(hi n).aemeasurable)).symm
#print axioms harmonic_events_infinite
end
end QRRecovery
