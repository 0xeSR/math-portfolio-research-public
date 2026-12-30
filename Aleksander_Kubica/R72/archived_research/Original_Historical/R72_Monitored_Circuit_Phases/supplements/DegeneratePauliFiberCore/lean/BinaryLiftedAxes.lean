import LiftedStabilizers
namespace DegeneratePauli
noncomputable section
open Equiv Finset
variable {U R T I J : Type*} [AddCommGroup U] [AddCommGroup R] [AddCommGroup T]

omit [AddCommGroup U] in
theorem real_axes_active (B : U→U→T) (p : I→U) (a : I→Bool) (active : I→U→Bool)
    (hactive : ∀i u,active i u=true ↔ (B u (p i)=0 ↔ a i=true))
    (i : I) (u : U) (ha : a i=true) (hb : B u (p i)=0) : active i u=true :=
  (hactive i u).mpr ⟨fun _=>ha,fun _=>hb⟩

theorem affine_real_lift_sum (B : U→U→T) (hzero : ∀v,B 0 v=0)
    (hadd : ∀u v w,B (u+v) w=B u w+B v w)
    (p : I→U) (s : I→R) (a : I→Bool) (active : I→U→Bool)
    (hp : ∀i,p i+p i=0) (hs : ∀i,s i+s i=0) (ha : ∀i u,active i (u+p i)=active i u)
    (hactive : ∀i u,active i u=true ↔ (B u (p i)=0 ↔ a i=true))
    (j : J→I) (hreal : ∀k,a (j k)=true) (hpair : ∀k l,B (p (j k)) (p (j l))=0)
    (F : Finset J) : orbitContains (affineGroup p s active hp hs ha) (∑k∈F,p (j k),∑k∈F,s (j k)) := by
  let G := affineGroup p s active hp hs ha
  let moves : J→G := fun k=>⟨affineMovePerm (p (j k)) (s (j k)) (active (j k)) (hp (j k)) (hs (j k)) (ha (j k)), Subgroup.subset_closure ⟨j k,rfl⟩⟩
  apply lifted_subset_sums G B hzero hadd (fun k=>p (j k)) (fun k=>s (j k)) hpair moves
  intro k u r hb
  change affineMove (p (j k)) (s (j k)) (active (j k)) (u,r)=(u+p (j k),r+s (j k))
  rw [affineMove,if_pos (real_axes_active B p a active hactive (j k) u (hreal k) hb)]

#print axioms real_axes_active
#print axioms affine_real_lift_sum
end
end DegeneratePauli
