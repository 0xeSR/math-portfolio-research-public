module

public import Vu.StubbornLowFrequency
public import Vu.StubbornModerateSpread

@[expose] public section

namespace Vu.StubbornLowBox
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

def lowConstant (ν δ : ℝ) : ℝ := Real.sqrt (Real.pi / ((2/Real.pi^2)*δ*ν^2))

theorem low_box_bound {n : ℕ} (hn : 0<n) (z : Fin n → ℝ)
    (N U ν δ C : ℝ) (hN : 0<N) (hU : 0<U) (hν : 0<ν) (hδ : 0<δ)
    (hC : C≤δ*U^2) (hnorm : ∑ i, (z i)^2≤C*N^2*n)
    (hspread : 2*δ*n≤((univ.filter (fun i : Fin n => ν*N≤|z i|)).card:ℝ)) :
    (∫ θ in Set.Icc (-(Real.pi/(2*U))/N) ((Real.pi/(2*U))/N),
      ∏ i, |Real.cos (z i*θ)|) ≤ lowConstant ν δ/(N*Real.sqrt n) := by
  obtain ⟨S,hS,hsp⟩ := Vu.StubbornModerateSpread.moderate_subset z N U ν δ C hN hU hδ.le hC hnorm hspread
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hSn : S.Nonempty := by
    apply Finset.card_pos.mp
    have : 0<(S.card:ℝ) := (mul_pos hδ hnR).trans_le hS
    exact_mod_cast this
  let a := (Real.pi/(2*U))/N
  have ha : 0<a := by dsimp [a]; positivity
  have hangle : ∀ θ ∈ Set.Icc (-a) a, ∀ i∈S, |θ*z i| ≤ Real.pi/2 := by
    intro θ hθ i hi
    rw [abs_mul]
    have h1 := mul_le_mul (abs_le.mpr hθ) (hsp i hi).2 (abs_nonneg _) ha.le
    refine h1.trans_eq ?_
    dsimp [a]
    field_simp <;> ring
  have hl := Vu.StubbornLowFrequency.low_frequency_integral_bound z S a (ν*N) hSn
    (mul_pos hν hN) hangle (fun i hi => (hsp i hi).1)
  have hcomm : (∫ θ in Set.Icc (-a) a, ∏ i, |Real.cos (θ*z i)|) =
      ∫ θ in Set.Icc (-a) a, ∏ i, |Real.cos (z i*θ)| := by
    apply integral_congr_ae
    filter_upwards [] with θ
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm θ]
  rw [hcomm] at hl
  have hden : 0<(2/Real.pi^2)*δ*(ν^2)*(N*Real.sqrt n)^2 := by positivity
  have hdenle : (2/Real.pi^2)*δ*(ν^2)*(N*Real.sqrt n)^2 ≤
      (2/Real.pi^2)*(S.card:ℝ)*(ν*N)^2 := by
    rw [mul_pow,Real.sq_sqrt hnR.le]
    calc
      _ = (2/Real.pi^2)*(δ*n)*(ν*N)^2 := by ring
      _ ≤ _ := by gcongr
  have he : Real.sqrt (Real.pi / ((2/Real.pi^2)*δ*(ν^2)*(N*Real.sqrt n)^2)) =
      lowConstant ν δ/(N*Real.sqrt n) := by
    rw [div_mul_eq_div_div,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    rfl
  calc
    _ ≤ Real.sqrt (Real.pi / ((2/Real.pi^2)*(S.card:ℝ)*(ν*N)^2)) := by
      simpa only [a,neg_div] using hl
    _ ≤ _ := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hden hdenle)).trans_eq he

#print axioms low_box_bound
end
end Vu.StubbornLowBox
