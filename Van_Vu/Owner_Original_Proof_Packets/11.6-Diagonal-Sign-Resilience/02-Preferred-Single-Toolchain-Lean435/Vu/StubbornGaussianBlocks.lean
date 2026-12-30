module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Vu.PortSupport
public import Vu.StubbornGridProjection

@[expose] public section

/-!
Elementary finite Gaussian lattice-sum bound by grouping nonnegative
integers into blocks of B consecutive terms. For a B ≥ 1, the sum is
at most 2B, using geometric majorants (1/2)^j for block j.
This proves the discrete estimate without Fourier or measure theory.
-/
namespace Vu.StubbornGaussianBlocks
open Finset
open scoped BigOperators

noncomputable def g (a : ℝ) (s : ℕ) : ℝ :=
  Real.exp (-(a * (s : ℝ))^2)

theorem block_term (a : ℝ) (B j i : ℕ) (ha : 0 ≤ a)
    (hB : 1 ≤ a * (B : ℝ)) :
    g a (j * B + i) ≤ (1 / 2 : ℝ)^j := by
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hji : (j : ℝ) ≤ a * (↑(j*B+i) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg ha (show 0 ≤ (i : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hB hj]
  have hj2 : (j : ℝ) ≤ (j : ℝ)^2 := by
    exact_mod_cast (show j ≤ j^2 by
      rw [pow_two]
      cases j with
      | zero => simp
      | succ j => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hsq : (j : ℝ)^2 ≤ (a * (↑(j*B+i) : ℝ))^2 := by
    exact sq_le_sq' (by linarith) hji
  have hbase : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)).2
    linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    g a (j * B + i) ≤ Real.exp (-(j : ℝ)) := by
      unfold g
      exact Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1))^j := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hbase _

theorem geometric_half_bound (j : ℕ) :
    (∑ i ∈ range j, (1 / 2 : ℝ)^i) ≤ 2 := by
  have h : (∑ i ∈ range j, (1 / 2 : ℝ)^i) = 2 * (1 - (1 / 2 : ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hn : 0 ≤ (1/2 : ℝ)^j := by positivity
  linarith

theorem gaussian_range_multiple (a : ℝ) (B n : ℕ) (ha : 0 ≤ a)
    (hB : 1 ≤ a * (B : ℝ)) :
    (∑ s ∈ range (n * B), g a s) ≤ (B : ℝ) *
        ∑ j ∈ range n, (1 / 2 : ℝ)^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, mul_add]
    apply add_le_add ih
    calc
      _ ≤ ∑ i ∈ range B, (1 / 2 : ℝ)^n :=
        sum_le_sum (fun i _ => block_term a B n i ha hB)
      _ = _ := by simp

theorem gaussian_range_bound (a : ℝ) (B n : ℕ) (ha : 0 ≤ a)
    (hB : 1 ≤ a * (B : ℝ)) :
    (∑ s ∈ range n, g a s) ≤ 2 * (B : ℝ) := by
  have hBpos : 0 < B := by
    by_contra hn
    have hb : B = 0 := Nat.eq_zero_of_not_pos hn
    norm_num [hb] at hB
  have hsubset : range n ⊆ range (n * B) := range_mono (Nat.le_mul_of_pos_right n hBpos)
  calc
    _ ≤ ∑ s ∈ range (n * B), g a s :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun s _ _ => Real.exp_nonneg _)
    _ ≤ (B : ℝ) * ∑ j ∈ range n, (1 / 2 : ℝ)^j :=
      gaussian_range_multiple a B n ha hB
    _ ≤ (B : ℝ) * 2 := mul_le_mul_of_nonneg_left (geometric_half_bound n) (by positivity)
    _ = _ := by ring


theorem gaussian_sign_subset (a : ℝ) (B n : ℕ) (ha : 0 ≤ a)
    (hB : 1 ≤ a * (B : ℝ)) (S : Finset ℤ)
    (hn : ∀ x ∈ S, x.natAbs < n)
    (hsgn : (∀ x ∈ S, 0 ≤ x) ∨ (∀ x ∈ S, x < 0)) :
    (∑ x ∈ S, g a x.natAbs) ≤ 2 * (B : ℝ) := by
  classical
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x.natAbs = y.natAbs → x = y := by
    intro x hx y hy he
    rcases hsgn with hsgn | hsgn
    · have hx' := hsgn x hx
      have hy' := hsgn y hy
      omega
    · have hx' := hsgn x hx
      have hy' := hsgn y hy
      omega
  have hs : S.image Int.natAbs ⊆ range n := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hn x hx)
  calc
    _ = ∑ y ∈ S.image Int.natAbs, g a y := by
      rw [sum_image]
      exact hinj
    _ ≤ ∑ y ∈ range n, g a y :=
      sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => Real.exp_nonneg _)
    _ ≤ _ := gaussian_range_bound a B n ha hB

theorem gaussian_integer_finset_bound (a : ℝ) (B n : ℕ) (ha : 0 ≤ a)
    (hB : 1 ≤ a * (B : ℝ)) (S : Finset ℤ)
    (hn : ∀ x ∈ S, x.natAbs < n) :
    (∑ x ∈ S, g a x.natAbs) ≤ 4 * (B : ℝ) := by
  classical
  have hp := gaussian_sign_subset a B n ha hB (S.filter fun x => 0 ≤ x)
    (fun x hx => hn x (mem_filter.mp hx).1)
    (Or.inl fun x hx => (mem_filter.mp hx).2)
  have hneg := gaussian_sign_subset a B n ha hB (S.filter fun x => ¬ 0 ≤ x)
    (fun x hx => hn x (mem_filter.mp hx).1)
    (Or.inr fun x hx => lt_of_not_ge (mem_filter.mp hx).2)
  rw [← sum_filter_add_sum_filter_not S (fun x => 0 ≤ x) (fun x => g a x.natAbs)]
  linarith

theorem gaussian_grid_bound (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (S : Finset ℤ) :
    (∑ x ∈ S, g a x.natAbs) ≤ 8 / a := by
  let B : ℕ := ⌈1/a⌉₊
  have hB : 1 ≤ a * (B : ℝ) := by
    have hc : 1/a ≤ (B : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ ha, mul_comm] at hc
  have hb : (B : ℝ) < 1/a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hone : 1 ≤ 1/a := (le_div_iff₀ ha).2 (by simpa using ha1)
  let n := (S.image Int.natAbs).sup id + 1
  have hn : ∀ x ∈ S, x.natAbs < n := by
    intro x hx
    have hsup : x.natAbs ≤ (S.image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (mem_image.mpr ⟨x,hx,rfl⟩)
    exact Nat.lt_succ_of_le hsup
  have h := gaussian_integer_finset_bound a B n ha.le hB S hn
  calc
    _ ≤ 4 * (B : ℝ) := h
    _ ≤ 4 * (1/a + 1) := mul_le_mul_of_nonneg_left hb.le (by norm_num)
    _ ≤ 4 * (1/a + 1/a) := by linarith only [hone]
    _ = 8/a := by ring


theorem projected_gaussian_grid_bound {k d : ℕ} (p : Fin d ↪ Fin k)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (S : Finset (Fin k → ℤ))
    (hi : Set.InjOn (Vu.StubbornGridProjection.project p) (S : Set (Fin k → ℤ))) :
    (∑ x ∈ S, ∏ i, g a (x i).natAbs) ≤ (8/a)^d := by
  classical
  let B : Finset ℤ := S.biUnion fun x =>
    (univ : Finset (Fin d)).image fun j => x (p j)
  have hB : ∀ x ∈ S, ∀ j, Vu.StubbornGridProjection.project p x j ∈ B := by
    intro x hx j
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  have w0 : ∀ x : ℤ, 0 ≤ g a x.natAbs := fun x => Real.exp_nonneg _
  have w1 : ∀ x : ℤ, g a x.natAbs ≤ 1 := by
    intro x
    unfold g
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hgrid := Vu.StubbornGridProjection.weighted_grid_bound p
    (fun z => g a z.natAbs) w0 w1 S B hi hB
  exact hgrid.trans (pow_le_pow_left₀ (sum_nonneg (fun z _ => w0 z))
    (gaussian_grid_bound a ha ha1 B) d)
#print axioms projected_gaussian_grid_bound

#print axioms gaussian_grid_bound

#print axioms block_term
#print axioms gaussian_range_bound
end Vu.StubbornGaussianBlocks
