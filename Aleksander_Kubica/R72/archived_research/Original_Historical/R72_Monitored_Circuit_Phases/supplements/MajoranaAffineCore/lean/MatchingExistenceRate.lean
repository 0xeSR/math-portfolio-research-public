import CutIntegrability
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
namespace MajoranaAffine
noncomputable section
variable {A : Type*} [DecidableEq A]

theorem finite_matching_exists (S T : Finset A) (h : S.card≤T.card) :
    ∃f : A→A,(∀a∈S,f a∈T) ∧ Set.InjOn f (S:Set A) := by
  classical
  let eS := Fintype.equivFin S
  let eT := Fintype.equivFin T
  have hcard : Fintype.card S≤Fintype.card T := by simpa using h
  let e : S↪T := (eS.toEmbedding.trans (Fin.castLEEmb hcard)).trans eT.symm.toEmbedding
  let f : A→A := fun a=>if ha:a∈S then (e ⟨a,ha⟩ : A) else a
  refine ⟨f,?_,?_⟩
  · intro a ha
    simp [f,ha]
  · intro a ha b hb hh
    change a∈S at ha
    change b∈S at hb
    simp only [f,dif_pos ha,dif_pos hb] at hh
    exact congrArg Subtype.val (e.injective (Subtype.ext hh))

theorem core_exact_fraction (m : ℕ) (hm : 0<m) :
    ((17*m-m:ℕ):ℚ)/(17*m:ℕ)=16/17 := by
  rw [core_rate]
  push_cast
  have hm' : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  field_simp

theorem all_informative_exact_fraction (m : ℕ) (hm : 0<m) :
    ((34*m-2*m:ℕ):ℚ)/(34*m:ℕ)=16/17 := by
  rw [all_informative_rate]
  push_cast
  have hm' : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  field_simp
  norm_num

#print axioms finite_matching_exists
#print axioms core_exact_fraction
#print axioms all_informative_exact_fraction
end
end MajoranaAffine
