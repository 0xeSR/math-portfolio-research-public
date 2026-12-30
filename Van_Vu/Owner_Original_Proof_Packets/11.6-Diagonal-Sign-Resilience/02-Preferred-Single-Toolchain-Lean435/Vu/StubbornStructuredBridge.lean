module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Vu.PortSupport

@[expose] public section

/-!
Finite deterministic bridge from a Euclidean sparse approximation to the
almost-constant (common value zero) coordinate-count condition. This is
the algebra behind HSW Lemma 5.1's reduction to the structured-null
estimate formalized by Xie. No quantitative probability input is proved.
-/
namespace Vu.StubbornStructuredBridge
open Finset
open scoped BigOperators
noncomputable section
open Classical

theorem large_coordinate_count {ι : Type*} [Fintype ι]
    (x v : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    ((univ.filter (fun i => t ≤ |x i|)).card : ℝ) ≤
      ((univ.filter (fun i => v i ≠ 0)).card : ℝ) +
        (∑ i, (x i - v i)^2) / t^2 := by
  let L := univ.filter (fun i => t ≤ |x i|)
  let S := univ.filter (fun i => v i ≠ 0)
  let R := univ.filter (fun i => v i = 0 ∧ t ≤ |x i|)
  have hsub : L ⊆ S ∪ R := by
    intro i hi
    have hi' : t ≤ |x i| := (mem_filter.mp hi).2
    by_cases hv : v i = 0
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ i, hv, hi'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ i, hv⟩))
  have hc : L.card ≤ S.card + R.card :=
    (card_le_card hsub).trans (card_union_le S R)
  have hc' : (L.card : ℝ) ≤ (S.card : ℝ) + R.card := by exact_mod_cast hc
  have hsq : ∀ i ∈ R, t^2 ≤ (x i-v i)^2 := by
    intro i hi
    obtain ⟨hz, hlarge⟩ := (mem_filter.mp hi).2
    have h := mul_le_mul hlarge hlarge ht.le (abs_nonneg (x i))
    simpa [hz, pow_two, ← sq_abs] using h
  have hsum : (R.card : ℝ) * t^2 ≤ ∑ i, (x i-v i)^2 := by
    calc
      (R.card : ℝ) * t^2 = ∑ _i ∈ R, t^2 := by simp
      _ ≤ ∑ i ∈ R, (x i-v i)^2 := sum_le_sum hsq
      _ ≤ ∑ i, (x i-v i)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro i _ _
        positivity)
  have hR : (R.card : ℝ) ≤ (∑ i, (x i-v i)^2) / t^2 :=
    (le_div_iff₀ (sq_pos_of_pos ht)).2 hsum
  change (L.card : ℝ) ≤ (S.card : ℝ) + _
  linarith

theorem compressible_count {N : ℕ} (hN : 0 < N)
    (x v : Fin N → ℝ) {δ ν ρ : ℝ} (hρ : 0 < ρ)
    (hs : ((univ.filter fun i => v i ≠ 0).card : ℝ) ≤ δ * N)
    (he : ∑ i, (x i-v i)^2 ≤ ν^2) :
    ((univ.filter fun i => ρ / Real.sqrt N ≤ |x i|).card : ℝ) ≤
      (δ + ν^2 / ρ^2) * N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh := Real.sqrt_pos.2 hn
  have ht : 0 < ρ / Real.sqrt N := div_pos hρ hh
  have h := large_coordinate_count x v ht
  have hle := div_le_div_of_nonneg_right he (sq_nonneg (ρ / Real.sqrt N))
  have hid : ν^2 / (ρ / Real.sqrt N)^2 = (ν^2 / ρ^2) * N := by
    rw [div_pow, div_div_eq_mul_div, Real.sq_sqrt hn.le]
    ring
  rw [hid] at hle
  rw [add_mul]
  linarith

#print axioms large_coordinate_count
#print axioms compressible_count
end
end Vu.StubbornStructuredBridge
