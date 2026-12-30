import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace GSWCI
noncomputable section
open Finset
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]
abbrev Potential (ι : Type*) := (ι × Bool) → ℝ
abbrev Assignment (ι : Type*) := ι → Bool
abbrev Observed (ι : Type*) := ι → ℝ
def obs (s : Assignment ι) (x : Potential ι) : Observed ι := fun i => x (i,s i)
def ate (x : Potential ι) : ℝ := (∑ i, (x (i,true)-x (i,false))) / Fintype.card ι
def Law (w : Ω → ℝ) : Prop := (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1
def prob (w : Ω → ℝ) (p : Ω → Prop) : ℝ := by
  classical
  exact ∑ j, (if p j then w j else 0)
theorem prob_mono {w : Ω → ℝ} (hw : Law w) {p q : Ω → Prop}
    (h : ∀ j, p j → q j) : prob w p ≤ prob w q := by
  classical
  apply sum_le_sum
  intro j _
  by_cases hp : p j
  · simp [prob,hp,h j hp]
  · by_cases hq : q j <;> simp [prob,hp,hq,hw.1]
def seen (s : Ω → Assignment ι) (p : ι × Bool) (j : Ω) : Prop := s j p.1 = p.2
def inclusion (w : Ω → ℝ) (s : Ω → Assignment ι) (p : ι × Bool) : ℝ := prob w (seen s p)
abbrev IntervalRule (ι Ω : Type*) := Ω → Observed ι → ℝ × ℝ
def covers (C : IntervalRule ι Ω) (s : Ω → Assignment ι) (x : Potential ι) (j : Ω) : Prop :=
  (C j (obs (s j) x)).1 ≤ ate x ∧ ate x ≤ (C j (obs (s j) x)).2
def coverage (w : Ω → ℝ) (s : Ω → Assignment ι) (C : IntervalRule ι Ω) (x : Potential ι) : ℝ :=
  prob w (covers C s x)
theorem probability_add_complement (w : Ω → ℝ) (hw : Law w) (p : Ω → Prop) :
    prob w p + prob w (fun j => ¬ p j) = 1 := by
  classical
  unfold prob
  rw [← sum_add_distrib,← hw.2]
  apply sum_congr rfl
  intro j _
  by_cases h : p j <;> simp [h]
theorem inclusion_pair (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι) (i : ι) :
    inclusion w s (i,true) + inclusion w s (i,false) = 1 := by
  unfold inclusion
  rw [← probability_add_complement w hw (seen s (i,true))]
  congr 2 <;> (funext j; apply propext; cases h : s j i <;> simp [seen,h])
end
end GSWCI
#print axioms GSWCI.prob_mono
#print axioms GSWCI.inclusion_pair
