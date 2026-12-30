import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Lattice
import AllParityOrbit
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem connected_permutations_in (G : Subgroup (Perm (A→Bool))) (E : A→A→Prop)
    (hconn : ∀a b,EdgePath E a b) (hgens : ∀a b,E a b→permuteLabels (Equiv.swap a b)∈G) :
    ∀e : Perm A,permuteLabels e∈G := by
  have hsub : Subgroup.closure (swapGenerators E)≤Subgroup.comap permuteHom G := by
    apply (Subgroup.closure_le _).2
    rintro p ⟨a,b,hab,rfl⟩
    exact hgens a b hab
  rw [connected_swaps_generate_all E hconn] at hsub
  intro e
  exact hsub (show e∈(⊤:Subgroup (Perm A)) by trivial)

theorem connected_pure_inconsistent_full (G : Subgroup (Perm (A→Bool)))
    (E : A→A→Prop) (v : A→Bool) (hconn : ∀a b,EdgePath E a b)
    (hneq : ∀a b,E a b→a≠b)
    (hgen : ∀a b,E a b→affinePerm a b (cutPhase v a b)∈G)
    (a b : A) (hab : a≠b) (phase : Bool) (hviol : phase≠cutPhase v a b)
    (hbad : affinePerm a b phase∈G) (x y : A→Bool)
    (hp : (support x).card%2=(support y).card%2) : ∃g : G,(g:Perm (A→Bool)) x=y := by
  let T := translatePerm v
  let H : Subgroup (Perm (A→Bool)) := G.map ((MulAut.conj T).toMonoidHom)
  have hT : T⁻¹=T := rfl
  have hImage (g : Perm (A→Bool)) (hg : g∈G) : T*g*T∈H := by
    change _∈G.map ((MulAut.conj T).toMonoidHom)
    refine ⟨g,hg,?_⟩
    simp [MulAut.conj_apply,hT]
  have hall : ∀e : Perm A,permuteLabels e∈H := by
    apply connected_permutations_in H E hconn
    intro u w huw
    have hh := hImage _ (hgen u w huw)
    change translatePerm v*affinePerm u w (cutPhase v u w)*translatePerm v∈H at hh
    rw [conjugate_affine_perm u w (hneq u w huw)] at hh
    cases h : cutPhase v u w <;> simpa [h,pure_affine_is_permutation] using hh
  have hshift : affinePerm a b true∈H := by
    have hh := hImage _ hbad
    change translatePerm v*affinePerm a b phase*translatePerm v∈H at hh
    rw [conjugate_affine_perm a b hab] at hh
    cases hh1:phase <;> cases hh2:cutPhase v a b <;> simp_all
  have hp' : (support (translate v x)).card%2=(support (translate v y)).card%2 := by
    rw [translation_support,translation_support,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
    · have h1 := Finset.card_sdiff_add_card_inter (support v) (support x)
      have h2 := Finset.card_sdiff_add_card_inter (support x) (support v)
      have h3 := Finset.card_sdiff_add_card_inter (support v) (support y)
      have h4 := Finset.card_sdiff_add_card_inter (support y) (support v)
      rw [Finset.inter_comm] at h2 h4
      omega
    · exact Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1)
    · exact Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1)
  obtain ⟨g,hg⟩ := inconsistent_full_parity_orbit H hall a b hab hshift (translate v x) (translate v y) hp'
  obtain ⟨f,hf,he⟩ := (g.property : (g:Perm (A→Bool))∈H)
  have he' : T*f*T=(g:Perm (A→Bool)) := by simpa [MulAut.conj_apply,hT] using he
  refine ⟨⟨f,hf⟩,?_⟩
  have hh : translate v (f x)=translate v y := by
    have heval := congrArg (fun e : Perm (A→Bool)=>e (translate v x)) he'
    rw [hg] at heval
    change translate v (f (translate v (translate v x)))=translate v y at heval
    rwa [translate_involution] at heval
  have hh' := congrArg (translate v) hh
  simpa only [translate_involution] using hh'

#print axioms connected_permutations_in
#print axioms connected_pure_inconsistent_full
end
end MajoranaAffine
