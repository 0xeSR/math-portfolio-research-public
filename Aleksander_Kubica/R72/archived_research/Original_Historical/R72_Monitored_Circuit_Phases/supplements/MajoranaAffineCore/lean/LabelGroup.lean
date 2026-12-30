import BalancedOrbit
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [DecidableEq A]

def translatePerm (v : A→Bool) : Perm (A→Bool) :=
  ⟨translate v,translate v,translate_involution v,translate_involution v⟩

def permuteLabels (e : Perm A) : Perm (A→Bool) where
  toFun x := fun i=>x (e.symm i)
  invFun x := fun i=>x (e i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def permuteHom : Perm A →* Perm (A→Bool) where
  toFun := permuteLabels
  map_one' := by ext x i; rfl
  map_mul' e f := by ext x i; rfl

def affinePerm (a b : A) (phase : Bool) : Perm (A→Bool) :=
  translatePerm (fun i=>phase && edgeMask a b i)*permuteLabels (Equiv.swap a b)

theorem affinePerm_apply (a b : A) (phase : Bool) (x : A→Bool) :
    affinePerm a b phase x=affine a b phase x := by
  funext i
  simp [affinePerm,translatePerm,permuteLabels,affine,swapAction,translate]

omit [DecidableEq A] in
theorem translatePerm_symm (v : A→Bool) : (translatePerm v).symm=translatePerm v := rfl

theorem conjugate_affine_perm (a b : A) (hab : a≠b) (v : A→Bool) (phase : Bool) :
    translatePerm v*affinePerm a b phase*translatePerm v =
    affinePerm a b (Bool.xor phase (cutPhase v a b)) := by
  ext x i
  simp only [Equiv.Perm.mul_apply,affinePerm_apply]
  exact congrArg (fun z : A→Bool=>z i) (affine_conjugacy a b hab v x phase)

theorem pure_affine_is_permutation (a b : A) : affinePerm a b false=permuteLabels (Equiv.swap a b) := by
  ext x
  simp only [affinePerm_apply,affine_zero_phase]
  simp [swapAction,permuteLabels]

theorem affine_true_times_swap (a b : A) : affinePerm a b true*permuteLabels (Equiv.swap a b)=translatePerm (edgeMask a b) := by
  ext x
  simp only [Equiv.Perm.mul_apply,affinePerm_apply]
  have hh : permuteLabels (Equiv.swap a b) x=swapAction a b x := by funext i; simp [permuteLabels,swapAction]
  rw [hh,affine_swap_gives_translation]
  rfl

omit [DecidableEq A] in
theorem translate_conjugated_by_perm (e : Perm A) (v : A→Bool) :
    permuteLabels e*translatePerm v*(permuteLabels e)⁻¹=translatePerm (fun i=>v (e.symm i)) := by
  ext x i
  simp [permuteLabels,translatePerm,translate]

theorem permuted_edge_mask (e : Perm A) (a b : A) :
    (fun i=>edgeMask a b (e.symm i))=edgeMask (e a) (e b) := by
  funext i
  simp only [edgeMask]
  have h1 : e.symm i=a↔i=e a := e.symm_apply_eq
  have h2 : e.symm i=b↔i=e b := e.symm_apply_eq
  simp [h1,h2]

theorem edge_translate_conjugated (e : Perm A) (a b : A) :
    permuteLabels e*translatePerm (edgeMask a b)*(permuteLabels e)⁻¹ = translatePerm (edgeMask (e a) (e b)) := by
  rw [translate_conjugated_by_perm,permuted_edge_mask]

#print axioms affinePerm_apply
#print axioms translatePerm_symm
#print axioms conjugate_affine_perm
#print axioms pure_affine_is_permutation
#print axioms affine_true_times_swap
#print axioms translate_conjugated_by_perm
#print axioms permuted_edge_mask
#print axioms edge_translate_conjugated
end
end MajoranaAffine
