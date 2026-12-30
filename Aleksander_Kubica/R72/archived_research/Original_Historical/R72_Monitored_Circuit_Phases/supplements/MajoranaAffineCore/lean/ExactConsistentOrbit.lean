import MixedConnectedOrbit
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [Fintype A] [DecidableEq A]

def consistentGenerators (E : A→A→Prop) (v : A→Bool) : Set (Perm (A→Bool)) :=
    {g | ∃a b,E a b ∧ g=affinePerm a b (cutPhase v a b)}

omit [Fintype A] in
theorem conjugate_consistent_generators (E : A→A→Prop) (v : A→Bool) (hne : ∀a b,E a b→a≠b) :
    ((MulAut.conj (translatePerm v)).toMonoidHom '' consistentGenerators E v)=
    permuteHom '' swapGenerators E := by
  ext g
  constructor
  · rintro ⟨f,⟨a,b,hab,rfl⟩,rfl⟩
    refine ⟨Equiv.swap a b,⟨a,b,hab,rfl⟩,?_⟩
    change permuteLabels (Equiv.swap a b)=translatePerm v*affinePerm a b (cutPhase v a b)*(translatePerm v)⁻¹
    rw [translatePerm_inv,conjugate_affine_perm a b (hne a b hab)]
    cases h:cutPhase v a b <;> simp [pure_affine_is_permutation]
  · rintro ⟨f,⟨a,b,hab,rfl⟩,rfl⟩
    refine ⟨affinePerm a b (cutPhase v a b),⟨a,b,hab,rfl⟩,?_⟩
    change translatePerm v*affinePerm a b (cutPhase v a b)*(translatePerm v)⁻¹=permuteLabels (Equiv.swap a b)
    rw [translatePerm_inv,conjugate_affine_perm a b (hne a b hab)]
    cases h:cutPhase v a b <;> simp [pure_affine_is_permutation]

theorem conjugate_consistent_group (E : A→A→Prop) (v : A→Bool)
    (hne : ∀a b,E a b→a≠b) (hconn : ∀a b,EdgePath E a b) :
    (Subgroup.closure (consistentGenerators E v)).map (MulAut.conj (translatePerm v)).toMonoidHom = (⊤ : Subgroup (Perm A)).map permuteHom := by
  rw [MonoidHom.map_closure,conjugate_consistent_generators E v hne,←MonoidHom.map_closure,connected_swaps_generate_all E hconn]

theorem exact_consistent_affine_orbit (E : A→A→Prop) (v x : A→Bool)
    (hne : ∀a b,E a b→a≠b) (hconn : ∀a b,EdgePath E a b) :
    (∃g : Subgroup.closure (consistentGenerators E v), (g:Perm (A→Bool)) (fun _=>false)=x) ↔
    (support x∩support v).card=(support x\support v).card := by
  rw [balanced_permutation_orbit]
  constructor
  · rintro ⟨g,hg⟩
    have hm : (MulAut.conj (translatePerm v)).toMonoidHom (g:Perm (A→Bool)) ∈
        (Subgroup.closure (consistentGenerators E v)).map (MulAut.conj (translatePerm v)).toMonoidHom := ⟨g,g.property,rfl⟩
    rw [conjugate_consistent_group E v hne hconn] at hm
    obtain ⟨e,_,he⟩ := hm
    refine ⟨e,?_⟩
    have heval := congrArg (fun f : Perm (A→Bool)=> f v) he
    change (fun i=>v (e.symm i))=translate v ((g:Perm (A→Bool)) (translate v v)) at heval
    have hzero : translate v v=(fun _=>false) := by funext i;cases h:v i <;> simp [translate,h]
    rw [hzero,hg] at heval
    rw [heval,translate_involution]
  · rintro ⟨e,he⟩
    have hm : permuteLabels e∈(⊤ : Subgroup (Perm A)).map permuteHom := ⟨e,by trivial,rfl⟩
    rw [←conjugate_consistent_group E v hne hconn] at hm
    obtain ⟨g,hg,hge⟩ := hm
    refine ⟨⟨g,hg⟩,?_⟩
    have hh := congrArg (fun f : Perm (A→Bool)=>f v) hge
    change translate v (g (translate v v))=(fun i=>v (e.symm i)) at hh
    have hzero : translate v v=(fun _=>false) := by funext i;cases h:v i <;> simp [translate,h]
    rw [hzero] at hh
    rw [←hh,translate_involution] at he
    exact he

#print axioms conjugate_consistent_generators
#print axioms conjugate_consistent_group
#print axioms exact_consistent_affine_orbit
end
end MajoranaAffine
