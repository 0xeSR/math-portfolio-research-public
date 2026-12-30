import CentralFibers
namespace DegeneratePauli
noncomputable section
open Equiv
variable {U R : Type*} [AddCommGroup U] [AddCommGroup R]

def affineMove (p : U) (s : R) (active : U→Bool) (x : U×R) : U×R :=
    if active x.1 then (x.1+p,x.2+s) else x

theorem affineMove_involutive (p : U) (s : R) (active : U→Bool)
    (hp : p+p=0) (hs : s+s=0) (ha : ∀u,active (u+p)=active u) :
    Function.Involutive (affineMove p s active) := by
  intro x
  rcases x with ⟨u,r⟩
  cases hh:active u <;> simp [affineMove,hh,ha,add_assoc,hp,hs]

def affineMovePerm (p : U) (s : R) (active : U→Bool)
    (hp : p+p=0) (hs : s+s=0) (ha : ∀u,active (u+p)=active u) : Perm (U×R) :=
    ⟨affineMove p s active,affineMove p s active,affineMove_involutive p s active hp hs ha,
      affineMove_involutive p s active hp hs ha⟩

theorem affineMove_commutes_shift (p : U) (s : R) (active : U→Bool) (x : U×R) (t : R) :
    affineMove p s active (shift t x)=shift t (affineMove p s active x) := by
  rcases x with ⟨u,r⟩
  cases hh:active u <;> simp [affineMove,shift,hh,add_left_comm,add_comm]

def centralPerms : Subgroup (Perm (U×R)) where
  carrier := {g | ∀x t,g (shift t x)=shift t (g x)}
  one_mem' := by intro x t; rfl
  mul_mem' := by
    intro g h hg hh x t
    change g (h (shift t x))=shift t (g (h x))
    rw [hh,hg]
  inv_mem' := by
    intro g hg x t
    apply g.injective
    calc
      _ = shift t x := g.apply_symm_apply _
      _ = g (shift t (g⁻¹ x)) := by rw [hg];simp

omit [AddCommGroup U] in
theorem generated_central_commutes (S : Set (Perm (U×R)))
    (h : ∀g∈S,∀x t,g (shift t x)=shift t (g x)) : centralCommutes (Subgroup.closure S) := by
  have hh : Subgroup.closure S≤centralPerms := (Subgroup.closure_le _).2 h
  intro g
  exact hh g.property

theorem generated_affine_central {I : Type*} (p : I→U) (s : I→R) (active : I→U→Bool)
    (hp : ∀i,p i+p i=0) (hs : ∀i,s i+s i=0) (ha : ∀i u,active i (u+p i)=active i u) :
    centralCommutes (Subgroup.closure (Set.range (fun i=>affineMovePerm (p i) (s i) (active i) (hp i) (hs i) (ha i)))) := by
  apply generated_central_commutes
  rintro g ⟨i,rfl⟩ x t
  exact affineMove_commutes_shift _ _ _ _ _

#print axioms affineMove_involutive
#print axioms affineMove_commutes_shift
#print axioms generated_central_commutes
#print axioms generated_affine_central
end
end DegeneratePauli
