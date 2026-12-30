import GSWCIExtended
namespace GSWCI
noncomputable section
open Finset
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω]

abbrev ExtendedRule (ι Ω : Type*) := Ω → Observed ι → Option ℝ × Option ℝ

def extCovers (C : ExtendedRule ι Ω) (s : Ω → Assignment ι) (x : Potential ι) (j : Ω) : Prop :=
  (match (C j (obs (s j) x)).1 with
   | none => True
   | some a => a ≤ ate x) ∧
  (match (C j (obs (s j) x)).2 with
   | none => True
   | some b => ate x ≤ b)

def reflLower (C : ExtendedRule ι Ω) : UpperRule ι Ω :=
  fun j y => ((C j (-y)).1).map Neg.neg

theorem ate_neg (x : Potential ι) : ate (-x) = -ate x := by
  unfold ate
  rw [← neg_div,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  ring

theorem intersection_bound (w : Ω → ℝ) (hw : Law w) (p q : Ω → Prop) :
    prob w p + prob w q ≤ 1+prob w (fun j => p j ∧ q j) := by
  classical
  unfold prob
  rw [← hw.2,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hp : p j <;> by_cases hq : q j <;> simp [hp,hq,hw.1]

theorem actual_extended_confidence (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (C : ExtendedRule ι Ω) (c : ℝ) (valid : ∀ x, c ≤ prob w (extCovers C s x))
    (x : Potential ι) :
    (2*c-1 ≤ prob w (fun j => (C j (obs (s j) x)).1 = none)) ∧
    (2*c-1 ≤ prob w (fun j => (C j (obs (s j) x)).2 = none)) ∧
    (4*c-3 ≤ prob w (fun j => (C j (obs (s j) x)).1 = none ∧
        (C j (obs (s j) x)).2 = none)) := by
  have hu : ∀ x, c ≤ prob w (upperCovers (fun j y => (C j y).2) s x) := by
    intro x
    apply (valid x).trans
    exact prob_mono hw (fun j hj => hj.2)
  have hupper := upper_infinite_forced w hw s (fun j y => (C j y).2) c hu x
  have hl : ∀ x, c ≤ prob w (upperCovers (reflLower C) s x) := by
    intro y
    apply (valid (-y)).trans
    apply prob_mono hw
    intro j hj
    have ho : obs (s j) (-y) = -obs (s j) y := rfl
    have hleft := hj.1
    change (match (C j (obs (s j) (-y))).1 with
       | none => True
       | some a => a ≤ ate (-y)) at hleft
    rw [ho,ate_neg] at hleft
    unfold upperCovers reflLower
    cases h : (C j (-obs (s j) y)).1 with
    | none => trivial
    | some a =>
      rw [h] at hleft
      change ate y ≤ -a
      linarith
  have hlower := upper_infinite_forced w hw s (reflLower C) c hl (-x)
  have he : upperInf (reflLower C) s (-x) =
      (fun j => (C j (obs (s j) x)).1 = none) := by
    funext j
    apply propext
    change ((C j (-obs (s j) (-x))).1).map Neg.neg = none ↔ _
    have ho : obs (s j) (-x) = -obs (s j) x := rfl
    rw [ho,neg_neg]
    cases h : (C j (obs (s j) x)).1 <;> simp
  rw [he] at hlower
  have hupper' : 2*c-1 ≤ prob w (fun j => (C j (obs (s j) x)).2 = none) := hupper
  refine ⟨hlower,hupper',?_⟩
  have hi := intersection_bound w hw (fun j => (C j (obs (s j) x)).1 = none)
      (fun j => (C j (obs (s j) x)).2 = none)
  linarith

#print axioms ate_neg
#print axioms actual_extended_confidence
end
end GSWCI
