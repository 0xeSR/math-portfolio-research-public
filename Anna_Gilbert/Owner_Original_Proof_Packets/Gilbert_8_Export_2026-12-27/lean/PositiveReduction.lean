import FiniteReduction
import MetricBridge

/-! Finite, strictly positive version of the Q4 parameter reduction.
Disconnected graphs are allowed. -/
namespace Gilbert.PositiveReduction
open Gilbert.FiniteReduction Gilbert.CliqueCut Gilbert.Cut Gilbert.MetricBridge
open Finset SimpleGraph

def Positive {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ) (io : Bool) :=
  ∃ S : Finset (Sym2 V), S.card ≤ k ∧ ↑S ⊆ G.edgeSet ∧
    ∃ l : Sym2 V → ℝ, (∀ e, 0 < l e) ∧ Consistent G l ∧
      (∀ e ∈ G.edgeSet, e ∉ S → l e = w e) ∧
      (io = true → ∀ e ∈ G.edgeSet, w e ≤ l e)

theorem positive_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 1 ≤ w e) (k : ℕ) (io : Bool) :
    Positive G w k io ↔
    ∃ S, S.card ≤ k ∧ (if io then IOMRFeasible G w S else MRFeasible G w S) := by
  classical
  constructor
  · rintro ⟨S,b,s,l,p,c,f,i⟩
    refine ⟨S,b,?_⟩
    split
    · exact ⟨s,l,fun e => (p e).le,i (by assumption),f,c⟩
    · exact ⟨s,l,fun e => (p e).le,f,c⟩
  · rintro ⟨S,b,h⟩
    have both : ↑S ⊆ G.edgeSet ∧ ∃ l : Sym2 V → ℝ, (∀ e, 0 ≤ l e) ∧
        Consistent G l ∧ (∀ e ∈ G.edgeSet, e ∉ S → l e = w e) ∧
        (io = true → ∀ e ∈ G.edgeSet, w e ≤ l e) := by
      split at h
      · obtain ⟨s,l,p,i,f,c⟩ := h
        exact ⟨s,l,p,c,f,fun _ => i⟩
      · obtain ⟨s,l,p,f,c⟩ := h
        exact ⟨s,l,p,c,f,fun a => False.elim (by contradiction)⟩
    obtain ⟨s,l,p,c,f,i⟩ := both
    obtain ⟨d,pm,r⟩ := extension G l p c
    refine ⟨S,b,s,fun e => max 1 (l e),fun _ => one_pos.trans_le (le_max_left _ _),
      restrict_pm G _ _ (floor_metric univ d pm).1 ?_,?_,?_⟩
    · intro x y a
      rw [floorOne,if_neg a.ne,r _ _ a]
    · intro e a m
      dsimp only
      rw [f e a m,max_eq_right (hw e)]
    · exact fun t e a => (i t e a).trans (le_max_right _ _)

theorem positive_reduction (I : Inst) [Finite I.U] :
    Finite (Target I) ∧ I.K ≤ 2 * (I.k * I.k * (I.k + 1)) + I.k ∧
      (∀ e, weights I e = 2 ∨ weights I e = 2 * (I.ell:ℝ) + 5) ∧
      ∀ io, I.Clique ↔ Positive (targetGraph I) (weights I) I.K io := by
  classical
  obtain ⟨fin,b,a,c⟩ := finite_reduction I
  letI : Fintype (Target I) := Fintype.ofFinite _
  have vals : ∀ e, weights I e = 2 ∨ weights I e = 2 * (I.ell:ℝ) + 5 := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [weights,wt,Sym2.lift_mk]
      split <;> simp
  have low : ∀ e, 1 ≤ weights I e := by
    intro e
    rcases vals e with h|h <;> rw [h] <;> linarith [Nat.cast_nonneg (α:=ℝ) I.ell]
  refine ⟨fin,b,vals,?_⟩
  intro io
  rw [positive_iff _ _ low]
  cases io
  · exact a
  · exact c

end Gilbert.PositiveReduction
#print axioms Gilbert.PositiveReduction.positive_reduction
