import SignedRankTwo
import Mathlib.Tactic
open RankTwo

namespace RankTwo
private lemma choose2 (k : ℕ) : (((k+2).choose 2 : ℕ):ℝ)= C (k+2) := by
  induction k with
  | zero => norm_num [C]; rfl
  | succ k ih =>
    have h : (k+1+2).choose 2 = (k+2).choose 1 + (k+2).choose 2 := Nat.choose_succ_succ _ _
    rw [h,Nat.cast_add,Nat.choose_one_right,ih]
    unfold C
    push_cast; ring

/-- Ordinary source polynomial evaluated from its normalized elementary coefficients. -/
noncomputable def fromCoeffs (d : ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), (-1:ℝ)^j * (d.choose j : ℝ) * a j * z^(d-j)

theorem coeffs_actual (k : ℕ) (p : Q) (z : ℝ) :
    fromCoeffs (k+2) (coeff p) z = poly k p z := by
  unfold fromCoeffs
  rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
  simp [coeff,poly,cut,pow_succ,choose2,C]
  ring

theorem source_product (k : ℕ) (p q : Q) (z : ℝ) :
    fromCoeffs (k+2) (fun j => coeff p j*coeff q j) z = poly k (conv p q) z := by
  simpa only [← def14] using coeffs_actual k (conv p q) z

#print axioms source_product
end RankTwo
