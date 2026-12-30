import Vu.StubbornGaussianBlocks
import Mathlib.Tactic

/-! Deterministic integer grid box count and eligibility transfer. The
Gaussian-weighted finite grid bound is imported from the checked module. -/
namespace Vu.StubbornBoxes

open Finset
open scoped BigOperators
open Classical
noncomputable section

variable {n : ℕ}

def boxIndex (m : ℕ) (y : Fin n → ℤ) : Fin n → ℤ := fun i => y i/(m:ℤ)

def continuousBox (m : ℕ) (q : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {z | ∀ i, (m:ℝ)*(q i:ℝ)-1/2 ≤ z i ∧ z i ≤ (m:ℝ)*((q i:ℝ)+1)-1/2}

lemma index_bounds (m : ℕ) (hm : 0<m) (y : ℤ) :
    (m:ℝ)*((y/(m:ℤ):ℤ):ℝ) ≤ (y:ℝ) ∧
    (y:ℝ) ≤ (m:ℝ)*(((y/(m:ℤ):ℤ):ℝ)+1)-1 := by
  have hmi : (0:ℤ)<m := by exact_mod_cast hm
  have he := Int.ediv_add_emod y (m:ℤ)
  have hl := Int.emod_nonneg y hmi.ne'
  have hr := Int.emod_lt_of_pos y hmi
  constructor
  · exact_mod_cast (show (m:ℤ)*(y/(m:ℤ))≤y by omega)
  · exact_mod_cast (show y≤(m:ℤ)*(y/(m:ℤ)+1)-1 by nlinarith)

lemma index_sq_le (m : ℕ) (hm : 0<m) (y : ℤ) :
    (((y/(m:ℤ):ℤ):ℝ))^2 ≤ 2*(y:ℝ)^2/(m:ℝ)^2+2 := by
  let q : ℝ := (((y/(m:ℤ):ℤ):ℝ))
  have hpos : 0<(m:ℝ) := by exact_mod_cast hm
  have hb := index_bounds m hm y
  change (m:ℝ)*q ≤ (y:ℝ) ∧ (y:ℝ) ≤ (m:ℝ)*(q+1)-1 at hb
  have hlow : (y:ℝ)/(m:ℝ)-1 ≤ q := by
    have hh := (div_le_iff₀ hpos).2 (show (y:ℝ)≤(q+1)*(m:ℝ) by nlinarith [hb.2])
    linarith
  have hhigh : q ≤ (y:ℝ)/(m:ℝ) := (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hb.1)
  have herr : |q-(y:ℝ)/(m:ℝ)|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hsq := (sq_le_sq' (abs_le.mp herr).1 (abs_le.mp herr).2)
  change q^2 ≤ 2*(y:ℝ)^2/(m:ℝ)^2+2
  rw [mul_div_assoc, ← div_pow]
  nlinarith only [hsq, sq_nonneg (q-2*((y:ℝ)/(m:ℝ)))]

lemma boxIndex_norm (m : ℕ) (hm : 0<m) (C : ℝ) (hC : 0≤C) (y : Fin n → ℤ)
    (hy : ∑ i, (y i:ℝ)^2 ≤ C*(m:ℝ)^2*n) :
    (∑ i, (boxIndex m y i:ℝ)^2) ≤ (2*C+2)*n := by
  have hs : (∑ i, (boxIndex m y i:ℝ)^2) ≤ ∑ i : Fin n, (2*(y i:ℝ)^2/(m:ℝ)^2+2) :=
    sum_le_sum (fun i _ => index_sq_le m hm (y i))
  have hpos : 0<(m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ ∑ i : Fin n, (2*(y i:ℝ)^2/(m:ℝ)^2+2) := hs
    _ = 2*(∑ i, (y i:ℝ)^2)/(m:ℝ)^2+2*n := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
      simp
      ring
    _ ≤ 2*(C*(m:ℝ)^2*n)/(m:ℝ)^2+2*n := by
      exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num)) (sq_nonneg _)) _
    _ = _ := by field_simp [hpos.ne']; ring

lemma gaussian_index_weight (q : Fin n → ℤ) :
    (∏ i, Vu.StubbornGaussianBlocks.g 1 (q i).natAbs) = Real.exp (-(∑ i, (q i:ℝ)^2)) := by
  unfold Vu.StubbornGaussianBlocks.g
  simp only [one_mul]
  rw [← Real.exp_sum, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  simpa only [Int.cast_natCast, Int.cast_pow] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_sq (q i))

/-- Every finite set of box indices with bounded squared radius admits
an exponential bound using the already checked Gaussian product sum. -/
theorem count_bounded_indices (Q : Finset (Fin n → ℤ)) (D : ℝ) (hD : 0≤D)
    (hQ : ∀ q∈Q, ∑ i, (q i:ℝ)^2≤D*n) :
    (Q.card:ℝ) ≤ (8*Real.exp D)^n := by
  let p : Fin n ↪ Fin n := Function.Embedding.refl _
  have hinj : Set.InjOn (Vu.StubbornGridProjection.project p) (Q : Set (Fin n → ℤ)) := by
    intro x _ y _ hxy
    exact hxy
  have hgrid := Vu.StubbornGaussianBlocks.projected_gaussian_grid_bound p 1 (by norm_num) (by norm_num) Q hinj
  rw [div_one] at hgrid
  have hmin : ∀ q∈Q, Real.exp (-(D*n)) ≤ ∏ i, Vu.StubbornGaussianBlocks.g 1 (q i).natAbs := by
    intro q hq
    rw [gaussian_index_weight, Real.exp_le_exp]
    linarith [hQ q hq]
  have hcard : (Q.card:ℝ)*Real.exp (-(D*n)) ≤ (8:ℝ)^n := by
    calc
      _ = ∑ _q ∈ Q, Real.exp (-(D*n)) := by simp
      _ ≤ ∑ q ∈ Q, ∏ i, Vu.StubbornGaussianBlocks.g 1 (q i).natAbs := sum_le_sum hmin
      _ ≤ _ := hgrid
  rw [Real.exp_neg] at hcard
  have hcard' : (Q.card:ℝ) ≤ (8:ℝ)^n*Real.exp (D*n) := by
    rw [← div_eq_mul_inv] at hcard
    exact (div_le_iff₀ (Real.exp_pos _)).mp hcard
  calc
    _ ≤ (8:ℝ)^n*Real.exp (D*n) := hcard'
    _ = _ := by rw [mul_comm D, Real.exp_nat_mul, mul_pow]

theorem box_count (m : ℕ) (hm : 0<m) (C : ℝ) (hC : 0≤C)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ y∈S, ∑ i, (y i:ℝ)^2≤C*(m:ℝ)^2*n) :
    ((S.image (boxIndex m)).card:ℝ) ≤ (8*Real.exp (2*C+2))^n := by
  apply count_bounded_indices _ _ (by positivity)
  intro q hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  exact boxIndex_norm m hm C hC y (hS y hy)

/-- Every z in a box attached to y differs from y coordinatewise by at most m. -/
lemma box_distance (m : ℕ) (hm : 0<m) (y : Fin n → ℤ) (z : Fin n → ℝ)
    (hz : z∈continuousBox m (boxIndex m y)) (i : Fin n) : |z i-(y i:ℝ)|≤m := by
  have hb := index_bounds m hm (y i)
  have hzi := hz i
  change (m:ℝ)*((y i/(m:ℤ):ℤ):ℝ)-1/2≤z i ∧ z i≤(m:ℝ)*(((y i/(m:ℤ):ℤ):ℝ)+1)-1/2 at hzi
  apply abs_le.mpr
  constructor <;> nlinarith [hb.1,hb.2,hzi.1,hzi.2]

/-- All coefficient vectors in the same continuous box satisfy compatible
spread and norm conditions. -/
theorem box_transfer (m : ℕ) (hm : 0<m) (y : Fin n → ℤ) (z : Fin n → ℝ)
    (hz : z∈continuousBox m (boxIndex m y)) (B : ℝ) (hmB : (m:ℝ)≤B/2) :
    (∑ i, (z i)^2) ≤ 2*(∑ i, (y i:ℝ)^2)+2*(m:ℝ)^2*n ∧
    (univ.filter (fun i : Fin n => B≤|(y i:ℝ)|)).card≤
      (univ.filter (fun i : Fin n => B/2≤|z i|)).card := by
  constructor
  · calc
      _ ≤ ∑ i : Fin n, (2*(y i:ℝ)^2+2*(m:ℝ)^2) := by
        apply sum_le_sum
        intro i _
        have hd := box_distance m hm y z hz i
        have hsq := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
        nlinarith [sq_nonneg (z i-2*(y i:ℝ))]
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp; ring
  · apply card_le_card
    intro i hi
    have hy := (mem_filter.mp hi).2
    have hd := box_distance m hm y z hz i
    rw [mem_filter]
    have ht := abs_sub_le (y i:ℝ) (z i) 0
    rw [sub_zero,sub_zero,abs_sub_comm (y i:ℝ) (z i)] at ht
    exact ⟨mem_univ _,by linarith⟩

#print axioms box_count
#print axioms box_transfer
end
end Vu.StubbornBoxes
