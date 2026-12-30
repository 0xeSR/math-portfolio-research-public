import RerandPair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace Rerand
noncomputable section
open Finset
variable {m : ℕ} {κ : Type*} [Fintype κ]

def factor (m : ℕ) : ℝ := ((2*m:ℝ)-1)/(2*m:ℝ)
def whitenedScore (e : κ → UnitIndex m → ℝ) (π : Perm m) : ℝ :=
  ∑ k, (contrast (e k) π)^2
def MahAccepted (e : κ → UnitIndex m → ℝ) (a : ℝ) (π : Perm m) : Prop :=
  factor m * whitenedScore e π ≤ a

theorem accepted_bound_on_support {Ω : Type*} [Fintype Ω] (A : Ω → Prop)
    (hp : 0 < acceptMass A) (f : Ω→ℝ) (C : ℝ) (h : ∀ j, A j → f j≤C) :
    accepted A f ≤ C := by
  classical
  rw [← accepted_const A hp C]
  unfold accepted
  apply div_le_div_of_nonneg_right _ hp.le
  apply avg_mono
  intro j
  by_cases hj : A j
  · simp [hj,h j hj]
  · simp [hj]

theorem contrast_flipAll (u : UnitIndex m → ℝ) (π : Perm m) :
    contrast u (permShift (fun _=>false) π) = -contrast u π := by
  rw [contrast_shift]
  unfold contrast
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp [sign]

theorem mah_flipAll (e : κ → UnitIndex m → ℝ) (a : ℝ) (π : Perm m) :
    MahAccepted e a (permShift (fun _=>false) π) ↔ MahAccepted e a π := by
  unfold MahAccepted whitenedScore
  simp_rw [contrast_flipAll,neg_sq]

theorem mah_zero_mean (e : κ → UnitIndex m → ℝ) (a : ℝ) (u : UnitIndex m→ℝ) :
    accepted (MahAccepted e a) (fun π => contrast u π) = 0 := by
  classical
  let f : Perm m→ℝ := fun π => if MahAccepted e a π then contrast u π else 0
  have he := Equiv.sum_comp (permShift (fun _=>false)) f
  have hneg (π : Perm m) : f (permShift (fun _=>false) π) = -f π := by
    dsimp [f]
    rw [if_congr (mah_flipAll e a π) rfl rfl,contrast_flipAll]
    split_ifs <;> simp
  simp_rw [hneg,sum_neg_distrib] at he
  have hz : ∑ π, f π = 0 := by linarith
  change (∑ π, f π)/(Fintype.card (Perm m):ℝ) / acceptMass (MahAccepted e a)=0
  simp [hz]

theorem actual_Mahalanobis_balance (hm : 0 < m) (e : κ → UnitIndex m → ℝ) (a : ℝ)
    (hp : 0 < acceptMass (MahAccepted e a)) (β : κ → ℝ) :
    accepted (MahAccepted e a) (fun π => (∑ k, β k*contrast (e k) π)^2) ≤
       (a/factor m)*(∑ k, (β k)^2) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hfac : 0 < factor m := by unfold factor; exact div_pos (by linarith) (by positivity)
  apply accepted_bound_on_support _ hp
  intro π hπ
  have h1 := sum_mul_sq_le_sq_mul_sq (univ : Finset κ) β (fun k=>contrast (e k) π)
  have hscore : whitenedScore e π ≤ a/factor m := by
    unfold MahAccepted at hπ
    exact (le_div_iff₀ hfac).mpr (by linarith)
  unfold whitenedScore at hscore
  exact h1.trans (by
    rw [mul_comm (a/factor m)]
    apply mul_le_mul_of_nonneg_left hscore
    positivity)

theorem actual_Mahalanobis_robustness (e : κ → UnitIndex m → ℝ) (a : ℝ)
    (hp : 0 < acceptMass (MahAccepted e a)) (u : UnitIndex m → ℝ)
    (hu : ∑ j, (u j)^2 ≤ 1) :
    accepted (MahAccepted e a) (fun π=> (contrast u π)^2) ≤
      16*(1+Real.log (2/acceptMass (MahAccepted e a))) := by
  simpa only [actual_contrast] using actual_permutation_log_robustness (MahAccepted e a) hp u hu

#print axioms mah_zero_mean
#print axioms actual_Mahalanobis_balance
#print axioms actual_Mahalanobis_robustness
end
end Rerand
