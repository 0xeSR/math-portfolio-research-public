import BalancedMatching
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
open Equiv
namespace MajoranaAffine
variable {A : Type*} [DecidableEq A]

inductive EdgePath (E : A→A→Prop) : A→A→Prop
  | refl (a : A) : EdgePath E a a
  | edge {a b : A} : E a b→EdgePath E a b
  | symm {a b : A} : EdgePath E a b→EdgePath E b a
  | trans {a b c : A} : EdgePath E a b→EdgePath E b c→EdgePath E a c

def swapGenerators (E : A→A→Prop) : Set (Perm A) := {p | ∃a b,E a b ∧ p=Equiv.swap a b}

theorem swap_mem_transitive (G : Subgroup (Perm A)) {a b c : A}
    (hab : swap a b∈G) (hbc : swap b c∈G) : swap a c∈G := by
  obtain rfl | hab' := eq_or_ne a b
  · exact hbc
  obtain rfl | hac := eq_or_ne a c
  · exact swap_self a ▸ G.one_mem
  rw [Equiv.swap_comm,←swap_mul_swap_mul_swap hab' hac]
  exact G.mul_mem (G.mul_mem hbc hab) hbc

theorem path_swap_in_closure (E : A→A→Prop) {a b : A} (h : EdgePath E a b) :
    Equiv.swap a b ∈ Subgroup.closure (swapGenerators E) := by
  induction h with
  | refl => rw [Equiv.swap_self]; exact Subgroup.one_mem _
  | edge e => exact Subgroup.subset_closure ⟨_,_,e,rfl⟩
  | symm h ih => rwa [Equiv.swap_comm]
  | trans h1 h2 ih1 ih2 => exact swap_mem_transitive _ ih1 ih2

theorem connected_swaps_generate_all [Finite A] (E : A→A→Prop)
    (h : ∀a b,EdgePath E a b) : Subgroup.closure (swapGenerators E)=⊤ := by
  apply top_unique
  intro p _
  induction p using Perm.swap_induction_on with
  | one => exact Subgroup.one_mem _
  | swap_mul f a b hne ih => exact Subgroup.mul_mem _ (path_swap_in_closure E (h a b)) (ih (by simp))

#print axioms swap_mem_transitive
#print axioms path_swap_in_closure
#print axioms connected_swaps_generate_all
end MajoranaAffine
