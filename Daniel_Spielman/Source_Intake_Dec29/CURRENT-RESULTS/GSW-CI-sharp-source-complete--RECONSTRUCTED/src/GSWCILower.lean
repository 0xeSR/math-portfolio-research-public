import GSWCIUpper
import Mathlib.Analysis.Normed.Group.Real
namespace GSWCI
noncomputable section
open Finset
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω]

theorem abs_ate_bound (x : Potential ι) (R : ℝ) (hR : ∀ p, |x p| ≤ R) :
    |ate x| ≤ 2*R := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold ate
  rw [abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  calc
    |∑ i, (x (i,true)-x (i,false))| ≤ ∑ i, |x (i,true)-x (i,false)| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ i : ι, 2*R := by
      apply sum_le_sum
      intro i _
      have ha : |x (i,true)-x (i,false)| ≤ |x (i,true)|+|x (i,false)| := by
        simpa using abs_sub_le (x (i,true)) 0 (x (i,false))
      linarith [hR (i,true),hR (i,false)]
    _ = (2*R)*(Fintype.card ι:ℝ) := by simp [mul_comm]

def maxRule : IntervalRule ι Ω := fun _ y => (-2*‖y‖,2*‖y‖)

theorem maxRule_guarantee (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (r : ℝ) (hr : ∀ p, r ≤ inclusion w s p) (x : Potential ι) :
    r ≤ coverage w s maxRule x := by
  classical
  obtain ⟨p,_,hp⟩ := exists_max_image (univ : Finset (ι × Bool)) (fun p => |x p|) univ_nonempty
  apply (hr p).trans
  apply prob_mono hw
  intro j hj
  have hs : obs (s j) x p.1 = x p := by
    change s j p.1 = p.2 at hj
    simp [obs,hj]
  have hbound : ∀ q, |x q| ≤ ‖obs (s j) x‖ := by
    intro q
    have hmax := hp q (mem_univ q)
    have hobs : |obs (s j) x p.1| ≤ ‖obs (s j) x‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (obs (s j) x) p.1
    rw [hs] at hobs; exact hmax.trans hobs
  have ha := abs_ate_bound x _ hbound
  exact ⟨by simpa [maxRule] using (abs_le.mp ha).1,by simpa [maxRule] using (abs_le.mp ha).2⟩

theorem exact_minimum_coverage (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι) :
    ∃ p : ι × Bool,
      (∀ q, inclusion w s p ≤ inclusion w s q) ∧
      (∀ C : IntervalRule ι Ω, ∃ x, coverage w s C x ≤ inclusion w s p) ∧
      (∀ x, inclusion w s p ≤ coverage w s maxRule x) := by
  obtain ⟨p,_,hp⟩ := exists_min_image (univ : Finset (ι × Bool)) (inclusion w s) univ_nonempty
  exact ⟨p,fun q => hp q (mem_univ q),fun C => bounded_interval_upper w hw s C p,
    fun x => maxRule_guarantee w hw s _ (fun q => hp q (mem_univ q)) x⟩

theorem exact_uniform_coverage (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (h : ∀ i, inclusion w s (i,true) = 1/2) :
    (∀ C : IntervalRule ι Ω, ∃ x, coverage w s C x ≤ 1/2) ∧
    (∀ x, 1/2 ≤ coverage w s maxRule x) := by
  constructor
  · intro C
    obtain ⟨x,hx⟩ := bounded_interval_upper w hw s C (Classical.arbitrary ι,true)
    exact ⟨x,by simpa [h] using hx⟩
  · intro x
    apply maxRule_guarantee w hw s _ _ x
    rintro ⟨i,b⟩
    cases b
    · have hpair := inclusion_pair w hw s i
      rw [h i] at hpair
      linarith
    · rw [h i]

#print axioms abs_ate_bound
#print axioms maxRule_guarantee
#print axioms exact_minimum_coverage
#print axioms exact_uniform_coverage
end
end GSWCI
