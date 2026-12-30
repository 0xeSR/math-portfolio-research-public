import GSWSeminormBudget
import Mathlib.Data.Fintype.Pi
namespace GSWSeminorm
noncomputable section
open Finset Set
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def covError (π : ι → ℝ) (X : ι → κ → ℝ) (s : Assign ι) (β : κ → ℝ) : ℝ :=
  ∑ i, (2*(indicator s i-π i) * ∑ k, X i k*β k)

abbrev Tests (ι κ : Type) := (ι × Bool) ⊕ (Outcome ι ⊕ (κ → ℝ))

def coefficient (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ) (X : ι → κ → ℝ) :
    Tests ι κ → Assign ι → ℝ
  | .inl (i,true), s => indicator s i
  | .inl (i,false), s => -indicator s i
  | .inr (.inl x), s => if p x ≤ 1 then (htEstimate π s x-ate x)^2 else 0
  | .inr (.inr β), s => if (∑ k, (β k)^2) ≤ 1 then (covError π X s β)^2 else 0

def budget (π : ι → ℝ) (R B : ℝ) : Tests ι κ → ℝ
  | .inl (i,true) => π i
  | .inl (i,false) => -π i
  | .inr (.inl _) => R
  | .inr (.inr _) => B

def jointDesign (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ) (X : ι → κ → ℝ)
    (R B : ℝ) : Set (Assign ι → ℝ) :=
  {w | law w ∧ marginals π id w ∧
    (∀ x, p x ≤ 1 → (∑ s, w s * (htEstimate π s x-ate x)^2) ≤ R) ∧
    (∀ β, (∑ k, (β k)^2) ≤ 1 → (∑ s, w s * (covError π X s β)^2) ≤ B)}

theorem exact_joint_design (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ)
    (X : ι → κ → ℝ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    jointDesign p π X R B = weightSet (coefficient p π X) (budget (κ := κ) π R B) := by
  classical
  ext w
  constructor
  · rintro ⟨hw,hm,hr,hb⟩
    refine ⟨hw,?_⟩
    have hmean (i : ι) : ∑ s, w s * indicator s i = π i := by
      have he := congrFun hm i
      simpa [Finset.sum_apply] using he
    intro j
    rcases j with ⟨i,t⟩ | (x|β)
    · cases t
      · simp [score,coefficient,budget, mul_neg, sum_neg_distrib,hmean]
      · simp [score,coefficient,budget,hmean]
    · by_cases hx : p x ≤ 1
      · simpa [score,coefficient,budget,hx] using hr x hx
      · simpa [score,coefficient,budget,hx] using hR
    · by_cases hβ : (∑ k, (β k)^2) ≤ 1
      · simpa [score,coefficient,budget,hβ] using hb β hβ
      · simpa [score,coefficient,budget,hβ] using hB
  · rintro ⟨hw,hh⟩
    refine ⟨hw,?_,?_,?_⟩
    · funext i
      have h₁ := hh (.inl (i,true))
      have h₂ := hh (.inl (i,false))
      simp [score,coefficient,budget,mul_neg, sum_neg_distrib] at h₁ h₂
      simpa [Finset.sum_apply] using le_antisymm h₁ h₂
    · intro x hx
      simpa [score,coefficient,budget,hx] using hh (.inr (.inl x))
    · intro β hβ
      simpa [score,coefficient,budget,hβ] using hh (.inr (.inr β))

theorem actual_joint_tradeoff (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ)
    (X : ι → κ → ℝ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    IsCompact (jointDesign p π X R B) ∧ Convex ℝ (jointDesign p π X R B) := by
  rw [exact_joint_design p π X hR hB]
  exact ⟨compact_weights _ _,convex_weights _ _⟩

#print axioms exact_joint_design
#print axioms actual_joint_tradeoff
end
end GSWSeminorm
