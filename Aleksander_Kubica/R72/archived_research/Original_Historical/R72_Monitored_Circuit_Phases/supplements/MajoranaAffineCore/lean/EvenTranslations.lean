import LabelGroup
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [Fintype A] [DecidableEq A]

def indicator (s : Finset A) : A→Bool := fun i=>decide (i∈s)

theorem indicator_support (x : A→Bool) : indicator (support x)=x := by
  funext i
  simp [indicator,mem_support]

theorem support_indicator (s : Finset A) : support (indicator s)=s := by
  ext i; simp [indicator,mem_support]

omit [Fintype A] in
theorem translation_pair_peel (s : Finset A) (a b : A) (ha : a∈s) (hb : b∈s) (hab : a≠b) :
    translatePerm (edgeMask a b)*translatePerm (indicator ((s.erase a).erase b))=translatePerm (indicator s) := by
  ext x i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi:i=a
  · subst i
    cases h:x a <;> simp [translatePerm,translate,edgeMask,indicator,ha,hab,h]
  · by_cases hj:i=b
    · subst i
      cases h:x b <;> simp [translatePerm,translate,edgeMask,indicator,hb,hi,h]
    · by_cases hmem:i∈s <;> cases h:x i <;> simp [translatePerm,translate,edgeMask,indicator,hi,hj,hmem,h]

omit [Fintype A] in
theorem all_even_translations (G : Subgroup (Perm (A→Bool)))
    (h : ∀a b,a≠b→translatePerm (edgeMask a b)∈G) (s : Finset A)
    (he : s.card%2=0) : translatePerm (indicator s)∈G := by
  classical
  induction hs:s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hzero:s=∅
    · subst s
      have hh : translatePerm (indicator (∅:Finset A))=1 := by
        ext x i
        cases hx:x i <;> simp [translatePerm,translate,indicator,hx]
      rw [hh];exact G.one_mem
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
      have hc : 0<s.card := Finset.card_pos.mpr ⟨a,ha⟩
      have hc2 : 0<(s.erase a).card := by rw [Finset.card_erase_of_mem ha];omega
      obtain ⟨b,hb⟩ := Finset.card_pos.mp hc2
      have hab : a≠b := Ne.symm (Finset.mem_erase.mp hb).1
      have hb' : b∈s := (Finset.mem_erase.mp hb).2
      have hcard : ((s.erase a).erase b).card=s.card-2 := by rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha];omega
      have hs' : ((s.erase a).erase b).card<n := by omega
      have he' : ((s.erase a).erase b).card%2=0 := by omega
      have hm := ih _ hs' ((s.erase a).erase b) he' rfl
      rw [←translation_pair_peel s a b ha hb' hab]
      exact G.mul_mem (h a b hab) hm

theorem even_translation_transitive (G : Subgroup (Perm (A→Bool)))
    (h : ∀a b,a≠b→translatePerm (edgeMask a b)∈G) (x y : A→Bool)
    (he : (support (translate x y)).card%2=0) : ∃g : G,(g:Perm (A→Bool)) x=y := by
  have hm := all_even_translations G h (support (translate x y)) he
  refine ⟨⟨translatePerm (indicator (support (translate x y))),hm⟩,?_⟩
  change translatePerm (indicator (support (translate x y))) x=y
  rw [indicator_support]
  funext i
  cases hx:x i <;> cases hy:y i <;> simp [translatePerm,translate,hx,hy]

#print axioms indicator_support
#print axioms support_indicator
#print axioms translation_pair_peel
#print axioms all_even_translations
#print axioms even_translation_transitive
end
end MajoranaAffine
