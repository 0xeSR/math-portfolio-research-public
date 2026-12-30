import ActivePotentials
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
namespace DegeneratePauli
noncomputable section
open Equiv
variable {U R I : Type*} [AddCommGroup U] [AddCommGroup R]

theorem quadratic_active_update (B : U→U→ZMod 2) (q : U→ZMod 2) (ell : U→+ZMod 2)
    (hq : ∀u v,q (u+v)=q u+q v+B u v) (d a : ZMod 2) (u p : U)
    (ha : B u p+a=1) :
    ell (u+p)+d*q (u+p) = ell u+d*q u+(ell p+d*(q p+1-a)) := by
  have h := ha
  have hb : B u p=1-a := eq_sub_of_add_eq h
  rw [map_add,hq,hb]
  ring

theorem quadratic_character_sufficient (B : U→U→ZMod 2) (q : U→ZMod 2) (ell : U→+ZMod 2)
    (hq0 : q 0=0) (hq : ∀u v,q (u+v)=q u+q v+B u v) (d : ZMod 2)
    (p : I→U) (s : I→R) (a : I→ZMod 2) (active : I→U→Bool)
    (hp : ∀i,p i+p i=0) (hs : ∀i,s i+s i=0) (ha : ∀i u,active i (u+p i)=active i u)
    (hbit : ∀i u,active i u=true→B u (p i)+a i=1) (lam : R→+ZMod 2)
    (hcompact : ∀i,lam (s i)=ell (p i)+d*(q (p i)+1-a i)) :
    annihilates (affineGroup p s active hp hs ha) (affineGroup_central p s active hp hs ha) lam := by
  apply (affine_potential_iff p s active hp hs ha lam).mpr
  refine ⟨fun u=>ell u+d*q u,by simp [hq0],?_⟩
  intro i u _ hact
  rw [hcompact]
  exact quadratic_active_update B q ell hq d (a i) u (p i) (hbit i u hact)

#print axioms quadratic_active_update
#print axioms quadratic_character_sufficient
end
end DegeneratePauli
