import RerandPair
import Mathlib.Data.Nat.Choose.Bounds
namespace Rerand
noncomputable section
open Finset
variable {m : ℕ}

def canonical (j : UnitIndex m) : ℝ := sign j.2
def extreme (π : Perm m) : Prop := (contrast canonical π)^2 = (2*m:ℝ)^2
def normalized (j : UnitIndex m) : ℝ := canonical j / Real.sqrt (2*m:ℝ)

def halfPerm (p q : Equiv.Perm (Fin m)) : Perm m where
  toFun j := (if j.2 then p j.1 else q j.1,j.2)
  invFun j := (if j.2 then p.symm j.1 else q.symm j.1,j.2)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

theorem half_extreme (p q : Equiv.Perm (Fin m)) : extreme (halfPerm p q) := by
  unfold extreme contrast canonical
  simp [halfPerm,sign]
  ring

theorem halfPerm_injective : Function.Injective
    (fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) => halfPerm p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have he := congrArg (fun f : Perm m => (f (i,true)).1) h
    exact he
  · apply Equiv.ext
    intro i
    have he := congrArg (fun f : Perm m => (f (i,false)).1) h
    exact he

theorem extreme_accept_lower : (1:ℝ)/(2:ℝ)^(2*m) ≤ acceptMass (extreme (m:=m)) := by
  classical
  have hc : Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) ≤
      Fintype.card {π : Perm m // extreme π} :=
    Fintype.card_le_of_injective
      (fun p => ⟨halfPerm p.1 p.2,half_extreme p.1 p.2⟩)
      (fun _ _ h=>halfPerm_injective (congrArg Subtype.val h))
  have hcard : (m.factorial:ℝ)^2 ≤ (Fintype.card {π : Perm m // extreme π}:ℝ) := by
    simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin] at hc
    exact_mod_cast (by simpa [pow_two] using hc)
  have he : acceptMass (extreme (m:=m)) =
      (Fintype.card {π : Perm m // extreme π}:ℝ)/((2*m).factorial:ℝ) := by
    unfold acceptMass avg
    rw [sum_boole,← Fintype.card_subtype,Fintype.card_perm,Fintype.card_prod]
    simp [mul_comm]
  rw [he]
  have hbin : ((2*m).choose m : ℝ) ≤ (2:ℝ)^(2*m) := by exact_mod_cast Nat.choose_le_two_pow (2*m) m
  have hfact : ((2*m).factorial:ℝ) = ((2*m).choose m:ℝ)*(m.factorial:ℝ)^2 := by
    have h := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [show m+m=2*m by omega] at h
    exact_mod_cast (by simpa [pow_two,mul_assoc] using h.symm)
  have hf : 0 < ((2*m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*m)
  apply (div_le_div_iff₀ (by positivity) hf).mpr
  rw [one_mul,hfact]
  exact (mul_le_mul_of_nonneg_right hbin (sq_nonneg _)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcard (by positivity))

theorem norm_normalized (hm : 0<m) :
    ∑ j : UnitIndex m, (normalized j)^2 = 1 := by
  have hn : 0 < (2*m:ℝ) := by positivity
  have ht := Real.sq_sqrt hn.le
  have h (j : UnitIndex m) : (normalized j)^2 = 1/(2*m:ℝ) := by
    unfold normalized canonical
    rw [div_pow,ht]
    cases j.2 <;> norm_num [sign]
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin]
  simp
  field_simp

theorem normalized_contrast_square (hm : 0<m) (π : Perm m) (h : extreme π) :
    (contrast normalized π)^2 = (2*m:ℝ) := by
  have hn : 0 < (2*m:ℝ) := by positivity
  have ht := Real.sq_sqrt hn.le
  have he : contrast normalized π = contrast canonical π / Real.sqrt (2*m:ℝ) := by
    unfold contrast normalized
    simp_rw [← sub_div]
    rw [sum_div]
  rw [he,div_pow,ht]
  unfold extreme at h
  rw [h]
  field_simp

theorem extreme_robustness (hm : 0<m) :
    (∑ j : UnitIndex m, (normalized j)^2 = 1) ∧
    (1:ℝ)/(2:ℝ)^(2*m) ≤ acceptMass (extreme (m:=m)) ∧
    accepted (extreme (m:=m)) (fun π=> (contrast normalized π)^2) = (2*m:ℝ) := by
  have hp : 0 < acceptMass (extreme (m:=m)) := lt_of_lt_of_le (by positivity) extreme_accept_lower
  refine ⟨norm_normalized hm,extreme_accept_lower,?_⟩
  rw [← accepted_const (extreme (m:=m)) hp (2*m:ℝ)]
  classical
  unfold accepted
  congr 1
  apply congrArg avg
  funext π
  by_cases h : extreme π
  · simp [h,normalized_contrast_square hm π h]
  · simp [h]

#print axioms extreme_accept_lower
#print axioms extreme_robustness
end
end Rerand
