module

public import Vu.StubbornXieModel

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Vu.StubbornXieLimits
open Vu.Stubborn Vu.StubbornXieModel Filter Finset
open scoped Topology BigOperators
noncomputable section

/-- The exact row-oriented cube-section endpoint, at exponent 99, gives
the shifted column-prefix bound with a fixed constant loss. -/
theorem span_limit_input
    (input : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Nat.card {v : Fin n → Fin (n+1) → Bool // ¬ SignSpanGood v}:ℝ) ≤
        (C/(n:ℝ)^99)*((2:ℝ)^(n+1))^n) :
    ∃ C≥(0:ℝ), ∀ᶠ n : ℕ in atTop,
      ((spanFailure n).card:ℝ)/prefixSize n ≤ C/((n:ℝ)+1)^99 := by
  obtain ⟨C,hC⟩ := input
  let D := max C 0
  have hD : 0≤D := le_max_right _ _
  refine ⟨D*2^99,by positivity,?_⟩
  filter_upwards [hC,eventually_ge_atTop (1:ℕ)] with n h hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hps : (0:ℝ)<prefixSize n := by unfold prefixSize; positivity
  rw [spanFailure_card_eq_row] 
  have he : ((2:ℝ)^(n+1))^n=prefixSize n := by rw [← pow_mul]; rfl
  rw [he] at h
  calc
    _ ≤ C/(n:ℝ)^99 := (div_le_iff₀ hps).mpr h
    _ ≤ D/(n:ℝ)^99 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = D*2^99/((2:ℝ)*n)^99 := by rw [mul_pow]; field_simp <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- Rank-deficient but signed-pair-free prefixes cost o(2^{-n}) under the
actual finite model, using the source rank estimate plus its pair correction. -/
theorem rect_limit_input
    (input : ∃ c>(0:ℝ), ∃ C>(0:ℝ), ∀ n r : ℕ, 1≤r → r<n →
      (Nat.card {v : Fin r → Fin n → Bool // v∈rectBool n r}:ℝ) /
        ((2:ℝ)^n)^r ≤ C*Real.exp (-c*(n:ℝ))/2^n+2*(n:ℝ)^4/4^n) :
    Tendsto (fun n => ((rectFailure n).card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0) := by
  obtain ⟨c,hc,C,hC,h⟩ := input
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlin := (tendsto_id.const_mul_atTop hc).comp htop
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
  have hpoly := ((tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 1)).const_mul 2
  have hz : Tendsto (fun n : ℕ => C*Real.exp (-c*((n:ℝ)+1)) +
      2*((n:ℝ)+1)^4/colSize n) atTop (𝓝 0) := by
    simpa [Function.comp_def,colSize,mul_div_assoc] using he.add hpoly
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall fun n => by unfold colSize prefixSize; positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h' := h (n+1) n hn (by omega)
    rw [← rectFailure_card_eq_row] at h'
    have heq : ((2:ℝ)^(n+1))^n = prefixSize n := by rw [← pow_mul]; rfl
    rw [heq] at h'
    push_cast at h'
    have hpos : 0<colSize n := by unfold colSize; positivity
    calc
      _ = ((rectFailure n).card:ℝ)/prefixSize n*colSize n := by ring
      _ ≤ (C*Real.exp (-c*((n:ℝ)+1))/2^(n+1)+2*((n:ℝ)+1)^4/4^(n+1))*colSize n :=
        mul_le_mul_of_nonneg_right h' hpos.le
      _ = _ := by
        have h4 : (4:ℝ)^(n+1)=(2:ℝ)^(n+1)*(2:ℝ)^(n+1) := by rw [← mul_pow]; norm_num
        rw [h4]
        unfold colSize
        field_simp <;> ring

#print axioms span_limit_input
#print axioms rect_limit_input
end
end Vu.StubbornXieLimits
