import RerandTail
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Rerand
noncomputable section
open Finset
variable {m : ℕ}
abbrev UnitIndex (m : ℕ) := Fin m × Bool
abbrev Perm (m : ℕ) := Equiv.Perm (UnitIndex m)

def sign (b : Bool) : ℝ := if b then 1 else -1
def flipPairs (s : Fin m → Bool) : Perm m where
  toFun p := (p.1,if s p.1 then p.2 else !p.2)
  invFun p := (p.1,if s p.1 then p.2 else !p.2)
  left_inv := by rintro ⟨i,b⟩; cases h : s i <;> cases b <;> simp [h]
  right_inv := by rintro ⟨i,b⟩; cases h : s i <;> cases b <;> simp [h]

def permShift (s : Fin m → Bool) : Perm m ≃ Perm m where
  toFun π := (flipPairs s).trans π
  invFun π := (flipPairs s).symm.trans π
  left_inv π := Equiv.ext fun p => by
    change π (flipPairs s ((flipPairs s).symm p)) = π p
    simp
  right_inv π := Equiv.ext fun p => by
    change π ((flipPairs s).symm (flipPairs s p)) = π p
    simp

def contrast (u : UnitIndex m → ℝ) (π : Perm m) : ℝ :=
  ∑ i, (u (π (i,true))-u (π (i,false)))

def assignment (π : Perm m) (j : UnitIndex m) : ℝ := sign (π.symm j).2

theorem actual_contrast (u : UnitIndex m → ℝ) (π : Perm m) :
    contrast u π = ∑ j, u j*assignment π j := by
  rw [← Equiv.sum_comp π]
  unfold assignment contrast
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [Fintype.sum_bool,sign]
  ring

theorem contrast_shift (u : UnitIndex m → ℝ) (π : Perm m) (s : Fin m → Bool) :
    contrast u (permShift s π) =
      ∑ i, sign (s i)*(u (π (i,true))-u (π (i,false))) := by
  unfold contrast
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [sign,permShift,flipPairs,h] <;> ring

theorem sign_mgf (v : Fin m → ℝ) :
    avg (fun s : Fin m → Bool => Real.exp (∑ i, sign (s i)*v i)) ≤
      Real.exp (∑ i, (v i)^2/2) := by
  classical
  unfold avg
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => Real.exp (sign b*v i))]
  have hs : ∀ i : Fin m, (∑ b : Bool, Real.exp (sign b*v i)) ≤ 2*Real.exp ((v i)^2/2) := by
    intro i
    simp [sign]
    have hc := Real.cosh_le_exp_half_sq (v i)
    rw [Real.cosh_eq] at hc
    linarith
  have hprod : (∏ i : Fin m, ∑ b : Bool, Real.exp (sign b*v i)) ≤
       ∏ i, (2*Real.exp ((v i)^2/2)) := by
    apply prod_le_prod
    · intro i _
      positivity
    · intro i _
      exact hs i
  calc
    _ ≤ (∏ i : Fin m, (2*Real.exp ((v i)^2/2))) / Fintype.card (Fin m → Bool) :=
        div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := by
      rw [prod_mul_distrib,← Real.exp_sum]
      simp

theorem paired_contrast_mgf (u : UnitIndex m → ℝ) (π : Perm m) (t : ℝ) :
    avg (fun s : Fin m→Bool => Real.exp (t*contrast u (permShift s π))) ≤
      Real.exp (t^2*(∑ j, (u j)^2)) := by
  let v : Fin m → ℝ := fun i => t*(u (π (i,true))-u (π (i,false)))
  have he : (fun s : Fin m→Bool => Real.exp (t*contrast u (permShift s π))) =
      (fun s => Real.exp (∑ i, sign (s i)*v i)) := by
    funext s
    rw [contrast_shift,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    dsimp [v]
    ring
  rw [he]
  refine (sign_mgf v).trans (Real.exp_le_exp.mpr ?_)
  calc
    (∑ i, (v i)^2/2) ≤ ∑ i, t^2*((u (π (i,true)))^2+(u (π (i,false)))^2) := by
      apply sum_le_sum
      intro i _
      dsimp [v]
      have h : (u (π (i,true))-u (π (i,false)))^2/2 ≤
          (u (π (i,true)))^2+(u (π (i,false)))^2 := by
        nlinarith [sq_nonneg (u (π (i,true))+u (π (i,false)))]
      have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
      nlinarith only [hm]
    _ = _ := by
      rw [← mul_sum,← Equiv.sum_comp π]
      rw [Fintype.sum_prod_type]
      congr 1
      apply sum_congr rfl
      intro i _
      simp [Fintype.sum_bool,add_comm]

theorem avg_avg_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun a=>avg (fun b=>f a b))=avg (fun b=>avg (fun a=>f a b)) := by
  unfold avg
  simp_rw [← sum_div]
  rw [sum_comm]
  rw [div_div,div_div,mul_comm]

theorem permutation_mgf (u : UnitIndex m → ℝ) (t : ℝ) :
    avg (fun π : Perm m => Real.exp (t*contrast u π)) ≤
      Real.exp (t^2*(∑ j, (u j)^2)) := by
  have hshift (s : Fin m→Bool) : avg (fun π : Perm m => Real.exp (t*contrast u (permShift s π))) =
      avg (fun π : Perm m => Real.exp (t*contrast u π)) := by
    unfold avg
    exact congrArg (fun a : ℝ => a / (Fintype.card (Perm m):ℝ)) (Equiv.sum_comp (permShift s) (fun π => Real.exp (t*contrast u π)))
  have he : avg (fun s : Fin m→Bool => avg (fun π : Perm m =>
      Real.exp (t*contrast u (permShift s π)))) =
      avg (fun π : Perm m => Real.exp (t*contrast u π)) := by
    simp_rw [hshift]
    unfold avg
    have hn : (Fintype.card (Fin m→Bool):ℝ) ≠ 0 := by positivity
    simp [hn]
  rw [← he,avg_avg_swap]
  have h := avg_mono _ (fun _ : Perm m => Real.exp (t^2*(∑ j, (u j)^2))) 
    (fun π=>paired_contrast_mgf u π t)
  refine h.trans ?_
  unfold avg
  have hn : (Fintype.card (Perm m):ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [hn]

theorem actual_permutation_log_robustness (A : Perm m → Prop) (hp : 0 < acceptMass A)
    (u : UnitIndex m → ℝ) (hu : ∑ j, (u j)^2 ≤ 1) :
    accepted A (fun π => (∑ j,u j*assignment π j)^2) ≤
       16*(1+Real.log (2/acceptMass A)) := by
  simp_rw [← actual_contrast]
  apply conditional_log_square A hp
  intro t
  refine (permutation_mgf u t).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

#print axioms actual_contrast
#print axioms permutation_mgf
#print axioms actual_permutation_log_robustness
end
end Rerand
