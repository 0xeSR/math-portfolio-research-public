import RerandMah
import RerandLower
namespace Rerand
noncomputable section
open Finset
variable {m : ℕ}

theorem assignment_sq (π : Perm m) (j : UnitIndex m) : (assignment π j)^2=1 := by
  unfold assignment sign
  split_ifs <;> norm_num

theorem assignment_energy (π : Perm m) : ∑ j, (assignment π j)^2 = (2*m:ℝ) := by
  simp_rw [assignment_sq]
  simp [Fintype.card_prod,mul_comm]

theorem assignment_balanced (π : Perm m) : ∑ j, assignment π j=0 := by
  rw [← Equiv.sum_comp π]
  unfold assignment
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [sign]

theorem normalized_balanced : ∑ j : UnitIndex m, normalized j = 0 := by
  unfold normalized canonical
  rw [Fintype.sum_prod_type]
  simp [sign,div_eq_mul_inv,mul_inv_rev] <;> ring

def complementScore (π : Perm m) : ℝ := (2*m:ℝ) - (contrast normalized π)^2

theorem projection_residual_exact (hm : 0<m) (π : Perm m) :
    (∑ j, (assignment π j-normalized j*contrast normalized π)^2) = complementScore π := by
  have hsum := actual_contrast normalized π
  calc
    _ = ∑ j, ((assignment π j)^2 - 2*contrast normalized π*(normalized j*assignment π j) +
        (contrast normalized π)^2*(normalized j)^2) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
      rw [assignment_energy,← hsum,norm_normalized hm]
      unfold complementScore
      ring

theorem complementScore_nonneg (hm : 0<m) (π : Perm m) : 0 ≤ complementScore π := by
  rw [← projection_residual_exact hm]
  positivity

theorem complementScore_zero_iff (hm : 0<m) (π : Perm m) : complementScore π=0 ↔ extreme π := by
  have hn : 0 < (2*m:ℝ) := by positivity
  have ht := Real.sq_sqrt hn.le
  have he : contrast normalized π = contrast canonical π / Real.sqrt (2*m:ℝ) := by
    unfold contrast normalized
    simp_rw [← sub_div]
    rw [sum_div]
  unfold complementScore extreme
  rw [he,div_pow,ht]
  constructor
  · intro h
    have hh : (contrast canonical π)^2/(2*m:ℝ) = (2*m:ℝ) := by linarith
    apply (div_eq_iff (ne_of_gt hn)).mp at hh
    nlinarith
  · intro h
    rw [h,pow_two,mul_div_cancel_right₀ _ (ne_of_gt hn),sub_self]

def gapThreshold (m : ℕ) : ℝ := by
  classical
  exact 1 / ((∑ π : Perm m, if 0 < complementScore π then 1/complementScore π else 0)+1)

theorem gap_pos : 0 < gapThreshold m := by
  classical
  unfold gapThreshold
  apply div_pos (by norm_num)
  have hsum : 0 ≤ ∑ π : Perm m, if 0 < complementScore π then 1/complementScore π else 0 := by
    apply sum_nonneg
    intro π _
    split_ifs with h
    · positivity
    · exact le_rfl
  linarith

theorem gap_small {π : Perm m} (hp : 0 < complementScore π) :
    gapThreshold m < complementScore π := by
  classical
  unfold gapThreshold
  let S : ℝ := ∑ q : Perm m, if 0 < complementScore q then 1/complementScore q else 0
  have hsum : 1/complementScore π ≤ S := by
    have hh : (if 0<complementScore π then 1/complementScore π else 0) ≤ S :=
      single_le_sum (f := fun q => if 0<complementScore q then 1/complementScore q else 0)
        (fun q _ => by change 0 ≤ (if 0 < complementScore q then 1/complementScore q else 0); split_ifs with h <;> positivity) (mem_univ π)
    simpa [hp] using hh
  have hs : 0 < S+1 := by linarith [div_pos (by norm_num : (0:ℝ)<1) hp]
  apply (div_lt_iff₀ hs).mpr
  have h := mul_le_mul_of_nonneg_right hsum hp.le
  rw [div_mul_cancel₀ _ hp.ne'] at h
  nlinarith

def projectedAcceptance (π : Perm m) : Prop :=
  factor m * complementScore π ≤ factor m * gapThreshold m

theorem projectedAcceptance_iff (hm : 0<m) (π : Perm m) : projectedAcceptance π ↔ extreme π := by
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hfac : 0<factor m := by
    unfold factor
    exact div_pos (by linarith) (by positivity)
  unfold projectedAcceptance
  rw [mul_le_mul_iff_right₀ hfac,← complementScore_zero_iff hm]
  constructor
  · intro h
    by_contra hz
    exact (not_lt_of_ge h) (gap_small (lt_of_le_of_ne (complementScore_nonneg hm π) (Ne.symm hz)))
  · intro h; rw [h]; exact gap_pos.le

theorem positive_threshold_extreme (hm : 0<m) :
    0 < factor m*gapThreshold m ∧
    (1:ℝ)/(2:ℝ)^(2*m) ≤ acceptMass (projectedAcceptance (m:=m)) ∧
    accepted (projectedAcceptance (m:=m)) (fun π => (contrast normalized π)^2) = (2*m:ℝ) := by
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hfac : 0<factor m := by unfold factor; exact div_pos (by linarith) (by positivity)
  have he : projectedAcceptance (m:=m) = extreme := by
    funext π
    exact propext (projectedAcceptance_iff hm π)
  rw [he]
  exact ⟨mul_pos hfac gap_pos,(extreme_robustness hm).2⟩

#print axioms assignment_balanced
#print axioms projection_residual_exact
#print axioms projectedAcceptance_iff
#print axioms positive_threshold_extreme
end
end Rerand
