import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Independent matrix proof of the repetition step in the weighted induction.
Gram is the matrix of weighted intersection volumes. -/
namespace Vu
open Finset
variable {I : Type}

private theorem scale (s : Finset I) (f : I → ℝ) (r : ℝ) :
    r * (∑ i ∈ s, f i) = ∑ i ∈ s, r * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, mul_add]

private theorem scaleR (s : Finset I) (f : I → ℝ) (r : ℝ) :
    (∑ i ∈ s, f i) * r = ∑ i ∈ s, f i * r := by
  simp only [mul_comm _ r, scale]

private theorem count_levels (n B : ℕ) (h : n ≤ B) :
    (∑ k ∈ range B, if k < n then (1:ℝ) else 0) = n := by
  rw [← sum_filter]
  have e : (range B).filter (fun k => k < n) = range n := by
    ext k
    simp
    grind
  simp [e]

/-- For every principal subset assume the inductive square bound.
Then repeating indices according to arbitrary natural loads costs only
one factor of B times the total load. Positive semidefiniteness is not needed. -/
theorem repeat_gram (s : Finset I) (G : I → I → ℝ) (c : ℝ)
    (load : I → ℕ) (B : ℕ) (cap : ∀ i ∈ s, load i ≤ B)
    (pos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ G i j)
    (ih : ∀ t : Finset I, t ⊆ s →
      (∑ i ∈ t, ∑ j ∈ t, G i j) ≤ c * (t.card : ℝ)) :
    (∑ i ∈ s, ∑ j ∈ s, (load i : ℝ) * load j * G i j) ≤
      (B : ℝ) * (c * ∑ i ∈ s, (load i : ℝ)) := by
  classical
  let L (i : I) (k : ℕ) : ℝ := if k < load i then 1 else 0
  let D (k : ℕ) (i j : I) := L i k * L j k * G i j
  have hij (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
      (load i : ℝ) * load j * G i j ≤ (B : ℝ) * ∑ k ∈ range B, D k i j := by
    have e : (∑ k ∈ range B, D k i j) =
        (min (load i) (load j) : ℕ) * G i j := by
      rw [← count_levels _ B (le_trans (min_le_left _ _) (cap i hi)), scaleR]
      apply sum_congr rfl
      intro k _
      simp only [D,L,lt_min_iff]
      split_ifs <;> simp_all only [zero_mul, one_mul] <;> grind
    rw [e, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pos i hi j hj)
    have aux : load i * load j ≤ B * min (load i) (load j) := by
      rcases le_total (load i) (load j) with h|h
      · rw [min_eq_left h, Nat.mul_comm (load i)]
        exact Nat.mul_le_mul_right _ (cap j hj)
      · rw [min_eq_right h]
        exact Nat.mul_le_mul_right _ (cap i hi)
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr aux
  have hd (k : ℕ) : (∑ i ∈ s, ∑ j ∈ s, D k i j) ≤ c * ∑ i ∈ s, L i k := by
    let t := s.filter (fun i => k < load i)
    have h := ih t (filter_subset _ _)
    have e : ∑ i ∈ s, L i k = (t.card : ℝ) := by
      unfold L t
      rw [← sum_filter]
      simp
    rw [e]
    refine le_trans (le_of_eq ?_) h
    unfold t
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [sum_filter]
    by_cases hi : k < load i <;> simp [D,L,hi,ite_mul]
  have A := sum_le_sum (s := s) (fun i hi => sum_le_sum (s := s) (hij i hi))
  simp only [← scale] at A
  refine le_trans A (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B))
  have H := sum_le_sum (s := range B) (fun k _ => hd k)
  rw [← scale, sum_comm (s := range B) (t := s)] at H
  have e : ∑ k ∈ range B, ∑ i ∈ s, L i k = ∑ i ∈ s, (load i : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i hi => count_levels _ _ (cap i hi))
  rw [e] at H
  refine le_trans (le_of_eq ?_) H
  exact sum_congr rfl (fun i _ => sum_comm)
end Vu
#print axioms Vu.repeat_gram
