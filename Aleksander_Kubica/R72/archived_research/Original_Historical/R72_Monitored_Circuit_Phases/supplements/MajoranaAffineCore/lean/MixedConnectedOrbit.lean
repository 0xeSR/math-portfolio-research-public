import MixedPropagation
namespace MajoranaAffine
noncomputable section
open Equiv
variable {A : Type*} [DecidableEq A]

theorem affinePerm_comm (a b : A) (phase : Bool) : affinePerm a b phase=affinePerm b a phase := by
  simp [affinePerm,edgeMask_comm a b,Equiv.swap_comm a b]

omit [DecidableEq A] in
theorem path_property_equiv (E : A→A→Prop) (P : A→Prop)
    (h : ∀a b,E a b→(P a↔P b)) {a b : A} (hp : EdgePath E a b) : P a↔P b := by
  induction hp with
  | refl => rfl
  | edge he => exact h _ _ he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mixed_connected_all_pair (G : Subgroup (Perm (A→Bool))) (E : A→A→Prop)
    (hconn : ∀a b,EdgePath E a b) (hgens : ∀a b,E a b→∃phase,affinePerm a b phase∈G)
    (r s : A) (hrs : r≠s) (hseed : translatePerm (edgeMask r s)∈G) (c d : A) (hcd : c≠d) :
    translatePerm (edgeMask c d)∈G := by
  let P : A→Prop := fun x=>x=r ∨ translatePerm (edgeMask r x)∈G
  have step (a b : A) (phase : Bool) (hF : affinePerm a b phase∈G) : P a→P b := by
    intro ha
    by_cases hb:b=r
    · exact Or.inl hb
    · right
      rcases ha with har|har
      · subst a
        by_cases hbs:b=s
        · simpa [hbs] using hseed
        · have hh : translatePerm (edgeMask s r)∈G := by rwa [edgeMask_comm]
          exact propagate_shared_endpoint G s r b (Ne.symm hrs) (Ne.symm hbs) (Ne.symm hb) phase hh hF
      · by_cases hab:a=b
        · rwa [←hab]
        · by_cases har':a=r
          · subst a
            by_cases hbs:b=s
            · simpa [hbs] using hseed
            · have hh : translatePerm (edgeMask s r)∈G := by rwa [edgeMask_comm]
              exact propagate_shared_endpoint G s r b (Ne.symm hrs) (Ne.symm hbs) (Ne.symm hb) phase hh hF
          · have hh := propagate_shared_endpoint G r a b (Ne.symm har') (Ne.symm hb) hab phase har hF
            exact edge_translation_transitive G r a b (Ne.symm hb) har hh
  have hprop : ∀x,P x := by
    intro x
    apply (path_property_equiv E P (fun a b hab=>?_ ) (hconn r x)).1
    · exact Or.inl rfl
    · obtain ⟨phase,hF⟩ := hgens a b hab
      refine ⟨step a b phase hF,step b a phase ?_⟩
      rwa [affinePerm_comm]
  by_cases hc:c=r
  · subst c
    exact (hprop d).resolve_left (Ne.symm hcd)
  · by_cases hd:d=r
    · subst d
      rw [edgeMask_comm]
      exact (hprop c).resolve_left hcd
    · have hc' := (hprop c).resolve_left hc
      have hd' := (hprop d).resolve_left hd
      rw [edgeMask_comm r c] at hc'
      exact edge_translation_transitive G c r d hcd hc' hd'

theorem mixed_connected_full_parity [Fintype A] (G : Subgroup (Perm (A→Bool))) (E : A→A→Prop)
    (hconn : ∀a b,EdgePath E a b) (hgens : ∀a b,E a b→∃phase,affinePerm a b phase∈G)
    (r s : A) (hrs : r≠s) (hseed : translatePerm (edgeMask r s)∈G) (x y : A→Bool)
    (hp : (support x).card%2=(support y).card%2) :
    ∃g : G,(g:Perm (A→Bool)) x=y :=
  even_translation_transitive G (mixed_connected_all_pair G E hconn hgens r s hrs hseed) x y (same_parity_translation x y hp)

#print axioms affinePerm_comm
#print axioms path_property_equiv
#print axioms mixed_connected_all_pair
#print axioms mixed_connected_full_parity
end
end MajoranaAffine
