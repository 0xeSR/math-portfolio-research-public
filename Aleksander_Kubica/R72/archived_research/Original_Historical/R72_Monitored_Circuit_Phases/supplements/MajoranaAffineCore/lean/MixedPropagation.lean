import Mathlib.Tactic.Group
import ConnectedAffineClassification
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
theorem translations_commute (v w : A→Bool) : translatePerm v*translatePerm w=translatePerm w*translatePerm v := by
  ext x i
  cases hv:v i <;> cases hw:w i <;> cases hx:x i <;> simp [translatePerm,translate,hv,hw,hx]

omit [DecidableEq A] in
theorem translatePerm_inv (v : A→Bool) : (translatePerm v)⁻¹=translatePerm v := rfl

theorem affine_conjugates_edge_translation (a b c d : A) (phase : Bool) :
    affinePerm a b phase*translatePerm (edgeMask c d)*(affinePerm a b phase)⁻¹ =
    translatePerm (edgeMask (Equiv.swap a b c) (Equiv.swap a b d)) := by
  let T := translatePerm (fun i=>phase && edgeMask a b i)
  let P := permuteLabels (Equiv.swap a b)
  let U := translatePerm (edgeMask c d)
  change (T*P)*U*(T*P)⁻¹= _
  have hh : P*U*P⁻¹=translatePerm (edgeMask (Equiv.swap a b c) (Equiv.swap a b d)) := edge_translate_conjugated _ _ _
  have hc : T*translatePerm (edgeMask (Equiv.swap a b c) (Equiv.swap a b d))=
      translatePerm (edgeMask (Equiv.swap a b c) (Equiv.swap a b d))*T := translations_commute _ _
  calc
    _ = T*(P*U*P⁻¹)*T⁻¹ := by rw [mul_inv_rev];group
    _ = _ := by rw [hh,hc,mul_assoc,mul_inv_cancel,mul_one]

theorem pair_translation_xor (a b c : A) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    translatePerm (edgeMask a b)*translatePerm (edgeMask a c)=translatePerm (edgeMask b c) := by
  ext x i
  by_cases hi:i=a
  · subst i;cases h:x a <;>simp [translatePerm,translate,edgeMask,hab,hac,h]
  · by_cases hj:i=b
    · subst i; cases h:x b <;>simp [translatePerm,translate,edgeMask,hi,hbc,h]
    · by_cases hk:i=c
      · subst i;cases h:x c <;>simp [translatePerm,translate,edgeMask,hi,hj,h]
      · cases h:x i <;> simp [translatePerm,translate,edgeMask,hi,hj,hk,h]

theorem edgeMask_comm (a b : A) : edgeMask a b=edgeMask b a := by
  funext i
  simp [edgeMask,Bool.or_comm]

theorem propagate_shared_endpoint (G : Subgroup (Perm (A→Bool)))
    (a b c : A) (hab : a≠b) (hac : a≠c) (hbc : b≠c) (phase : Bool)
    (hT : translatePerm (edgeMask a b)∈G) (hF : affinePerm b c phase∈G) :
    translatePerm (edgeMask b c)∈G := by
  have hh := G.mul_mem (G.mul_mem hF hT) (G.inv_mem hF)
  rw [affine_conjugates_edge_translation,Equiv.swap_apply_of_ne_of_ne hab hac,Equiv.swap_apply_left] at hh
  rw [←pair_translation_xor a b c hab hac hbc]
  exact G.mul_mem hT hh

theorem edge_translation_transitive (G : Subgroup (Perm (A→Bool)))
    (a b c : A) (hac : a≠c) (h1 : translatePerm (edgeMask a b)∈G) (h2 : translatePerm (edgeMask b c)∈G) :
    translatePerm (edgeMask a c)∈G := by
  by_cases hab:a=b
  · simpa [hab] using h2
  · by_cases hbc:b=c
    · simpa [hbc] using h1
    · rw [edgeMask_comm a b] at h1
      rw [←pair_translation_xor b a c (Ne.symm hab) hbc hac]
      exact G.mul_mem h1 h2

#print axioms translations_commute
#print axioms translatePerm_inv
#print axioms affine_conjugates_edge_translation
#print axioms pair_translation_xor
#print axioms edgeMask_comm
#print axioms propagate_shared_endpoint
#print axioms edge_translation_transitive
end
end MajoranaAffine
