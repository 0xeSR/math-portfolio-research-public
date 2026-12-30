import EvenTranslations
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [DecidableEq A]

theorem pair_permutation (a b c d : A) (hab : a≠b) (hcd : c≠d) :
    ∃e : Perm A,e a=c ∧ e b=d := by
  let t := Equiv.swap a c
  let e : Perm A := Equiv.swap (t b) d * t
  have ha : t a=c := Equiv.swap_apply_left a c
  have hb : t b≠c := by rw [←ha];exact t.injective.ne (Ne.symm hab)
  refine ⟨e,?_,?_⟩
  · change Equiv.swap (t b) d (t a)=c
    rw [ha,Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) hcd]
  · change Equiv.swap (t b) d (t b)=d
    exact Equiv.swap_apply_left _ _

theorem one_translation_all_pair (G : Subgroup (Perm (A→Bool)))
    (hall : ∀e : Perm A,permuteLabels e∈G) (a b : A) (hab : a≠b)
    (hshift : translatePerm (edgeMask a b)∈G) (c d : A) (hcd : c≠d) :
    translatePerm (edgeMask c d)∈G := by
  obtain ⟨e,he1,he2⟩ := pair_permutation a b c d hab hcd
  have hh := G.mul_mem (G.mul_mem (hall e) hshift) (G.inv_mem (hall e))
  rw [edge_translate_conjugated,he1,he2] at hh
  exact hh

theorem inconsistent_generator_all_pair (G : Subgroup (Perm (A→Bool)))
    (hall : ∀e : Perm A,permuteLabels e∈G) (a b : A) (hab : a≠b)
    (hshift : affinePerm a b true∈G) (c d : A) (hcd : c≠d) :
    translatePerm (edgeMask c d)∈G := by
  apply one_translation_all_pair G hall a b hab _ c d hcd
  rw [←affine_true_times_swap]
  exact G.mul_mem hshift (hall _)

theorem same_parity_translation [Fintype A] (x y : A→Bool)
    (hp : (support x).card%2=(support y).card%2) : (support (translate x y)).card%2=0 := by
  rw [translation_support,Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter (support x) (support y)
    have h2 := Finset.card_sdiff_add_card_inter (support y) (support x)
    rw [Finset.inter_comm] at h2
    omega
  · rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1

theorem inconsistent_full_parity_orbit [Fintype A] (G : Subgroup (Perm (A→Bool)))
    (hall : ∀e : Perm A,permuteLabels e∈G) (a b : A) (hab : a≠b)
    (hshift : affinePerm a b true∈G) (x y : A→Bool)
    (hp : (support x).card%2=(support y).card%2) : ∃g : G,(g:Perm (A→Bool)) x=y := by
  apply even_translation_transitive G (inconsistent_generator_all_pair G hall a b hab hshift)
  exact same_parity_translation x y hp

#print axioms pair_permutation
#print axioms one_translation_all_pair
#print axioms inconsistent_generator_all_pair
#print axioms same_parity_translation
#print axioms inconsistent_full_parity_orbit
end
end MajoranaAffine
