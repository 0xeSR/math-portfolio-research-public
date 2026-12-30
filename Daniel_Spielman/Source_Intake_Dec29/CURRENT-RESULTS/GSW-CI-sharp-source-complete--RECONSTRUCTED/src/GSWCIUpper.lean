import GSWCIModel
namespace GSWCI
noncomputable section
open Finset
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω]

def spike (p : ι × Bool) (A : ℝ) : Potential ι := by
  classical
  exact fun q => if q = p then (if p.2 then (Fintype.card ι:ℝ)*A else -(Fintype.card ι:ℝ)*A) else 0

theorem ate_spike (p : ι × Bool) (A : ℝ) : ate (spike p A) = A := by
  classical
  rcases p with ⟨i,b⟩
  unfold ate
  rw [sum_eq_single i]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    cases b <;> simp [spike] <;> field_simp
  · intro k _ hki
    cases b <;> simp [spike, hki]
  · simp

theorem unseen_obs_spike (s : Ω → Assignment ι) (p : ι × Bool) (A : ℝ) (j : Ω)
    (h : ¬ seen s p j) : obs (s j) (spike p A) = 0 := by
  classical
  funext i
  have hi : (i,s j i) ≠ p := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change i = p.1 at h₁
    change s j i = p.2 at h₂
    rw [h₁] at h₂
    exact h h₂
  simp [obs,spike,hi]

theorem bounded_interval_upper (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (C : IntervalRule ι Ω) (p : ι × Bool) : ∃ x, coverage w s C x ≤ inclusion w s p := by
  classical
  let M : ℝ := (∑ j, |(C j 0).2|) + 1
  refine ⟨spike p M, prob_mono hw ?_⟩
  intro j hj
  by_contra h
  have h0 : obs (s j) (spike p M) = 0 := unseen_obs_spike s p M j h
  have hupper := hj.2
  rw [ate_spike,h0] at hupper
  have hc : |(C j 0).2| ≤ ∑ t, |(C t 0).2| :=
    single_le_sum (fun t _ => abs_nonneg (C t 0).2) (mem_univ j)
  have hle := (le_abs_self (C j 0).2).trans hc
  dsimp [M] at hupper
  linarith

#print axioms ate_spike
#print axioms unseen_obs_spike
#print axioms bounded_interval_upper
end
end GSWCI
