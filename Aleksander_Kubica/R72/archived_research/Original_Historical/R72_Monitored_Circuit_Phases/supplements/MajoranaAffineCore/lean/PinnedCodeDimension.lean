import MatchingExistenceRate
import Mathlib.Data.Fintype.Pi
namespace MajoranaAffine
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def pinnedEquiv (S : Finset A) (v : A→Bool) :
    {x : A→Bool // ∀a∈S,x a=v a} ≃ (↥(Sᶜ : Finset A)→Bool) where
  toFun x := fun a=>x.1 a.1
  invFun x := ⟨fun a=>if ha:a∈S then v a else x ⟨a,Finset.mem_compl.mpr ha⟩,by
    intro a ha
    simp [ha]⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    by_cases ha:a∈S
    · simp [ha,x.property a ha]
    · simp [ha]
  right_inv x := by
    funext a
    have ha : (a:A)∉S := Finset.mem_compl.mp a.property
    simp [ha]

theorem pinned_code_basis_count (S : Finset A) (v : A→Bool) :
    Fintype.card {x : A→Bool // ∀a∈S,x a=v a}=2^(Fintype.card A-S.card) := by
  classical
  rw [Fintype.card_congr (pinnedEquiv S v),Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl]

#print axioms pinned_code_basis_count
end
end MajoranaAffine
