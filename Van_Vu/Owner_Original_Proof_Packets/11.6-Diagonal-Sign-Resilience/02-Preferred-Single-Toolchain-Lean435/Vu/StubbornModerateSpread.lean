module

public import Vu.PortSupport

@[expose] public section

/-! From a squared norm cap and many lower-spread coordinates, select a
positive fraction whose magnitudes have both lower and upper constant-scale
bounds. Used in the low-frequency Gaussian integral. -/
namespace Vu.StubbornModerateSpread
open Finset
open scoped BigOperators
open Classical
noncomputable section

variable {n : ℕ}

theorem moderate_subset (z : Fin n → ℝ) (N U ν δ C : ℝ)
    (hN : 0<N) (hU : 0<U) (hδ : 0≤δ) (hC : C≤δ*U^2)
    (hnorm : ∑ i, (z i)^2≤C*N^2*n)
    (hspread : 2*δ*n≤((univ.filter (fun i : Fin n => ν*N≤|z i|)).card:ℝ)) :
    ∃ S : Finset (Fin n), δ*n≤(S.card:ℝ) ∧ ∀ i∈S, ν*N≤|z i| ∧ |z i|≤U*N := by
  let Hi := (univ : Finset (Fin n)).filter (fun i => U*N< |z i|)
  let Lo := (univ : Finset (Fin n)).filter (fun i => ν*N≤|z i|)
  let S := (univ : Finset (Fin n)).filter (fun i => ν*N≤|z i| ∧ |z i|≤U*N)
  have hHiMass : (Hi.card:ℝ)*(U*N)^2≤∑ i, (z i)^2 := by
    calc
      _ = ∑ _i ∈ Hi, (U*N)^2 := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Hi, (z i)^2 := by
        apply sum_le_sum
        intro i hi
        have h : U*N< |z i| := (mem_filter.mp hi).2
        rw [← sq_abs (z i)]
        exact pow_le_pow_left₀ (by positivity) h.le _
      _ ≤ ∑ i : Fin n, (z i)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have hHi : (Hi.card:ℝ)≤δ*n := by
    apply (mul_le_mul_iff_left₀ (show 0<(U*N)^2 by positivity)).mp
    calc
      _ ≤ ∑ i, (z i)^2 := hHiMass
      _ ≤ C*N^2*n := hnorm
      _ ≤ (δ*U^2)*N^2*n := by gcongr
      _ = _ := by ring
  have hsub : Lo⊆S∪Hi := by
    intro i hi
    have hlo : ν*N≤|z i| := (mem_filter.mp hi).2
    by_cases hup : |z i|≤U*N
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hlo,hup⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hup⟩))
  have hcard : Lo.card≤S.card+Hi.card := (card_le_card hsub).trans (card_union_le _ _)
  have hc : (Lo.card:ℝ)≤(S.card:ℝ)+(Hi.card:ℝ) := by exact_mod_cast hcard
  refine ⟨S,?_,?_⟩
  · change 2*δ*n≤(Lo.card:ℝ) at hspread
    linarith only [hspread,hc,hHi]
  · intro i hi
    exact (mem_filter.mp hi).2

#print axioms moderate_subset
end
end Vu.StubbornModerateSpread
