import ActivePotentials
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace DegeneratePauli
noncomputable section
open Equiv Finset
variable {U R T I J : Type*} [AddCommGroup U] [AddCommGroup R] [AddCommGroup T]

theorem orthogonal_subset_sum (B : U→U→T) (hzero : ∀v,B 0 v=0)
    (hadd : ∀u v w,B (u+v) w=B u w+B v w) (p : J→U)
    (hpair : ∀i j,B (p i) (p j)=0) (F : Finset J) (j : J) : B (∑i∈F,p i) (p j)=0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hzero]
  | insert i F hi ih => rw [sum_insert hi,hadd,hpair,ih,zero_add]

theorem lifted_subset_sums (G : Subgroup (Perm (U×R))) (B : U→U→T)
    (hzero : ∀v,B 0 v=0) (hadd : ∀u v w,B (u+v) w=B u w+B v w)
    (p : J→U) (s : J→R) (hpair : ∀i j,B (p i) (p j)=0)
    (moves : J→G) (hmoves : ∀i u r,B u (p i)=0→(moves i : Perm (U×R)) (u,r)=(u+p i,r+s i))
    (F : Finset J) : orbitContains G (∑i∈F,p i,∑i∈F,s i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using orbit_zero G
  | insert i F hi ih =>
    have h := orbit_action G (moves i) _ ih
    rw [hmoves _ _ _ (orthogonal_subset_sum B hzero hadd p hpair F i)] at h
    simpa only [sum_insert hi,add_comm] using h

theorem lifted_subset_sums_radical (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (B : U→U→T) (hzero : ∀v,B 0 v=0) (hadd : ∀u v w,B (u+v) w=B u w+B v w)
    (p : J→U) (s : J→R) (hpair : ∀i j,B (p i) (p j)=0)
    (moves : J→G) (hmoves : ∀i u r,B u (p i)=0→(moves i : Perm (U×R)) (u,r)=(u+p i,r+s i))
    (F : Finset J) (t : R) :
    orbitContains G (∑i∈F,p i,(∑i∈F,s i)+t) ↔ t∈radicalReachable G hc :=
  same_fiber_translation_iff G hc _ _ _ (lifted_subset_sums G B hzero hadd p s hpair moves hmoves F)

theorem lifted_detection (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (B : U→U→T) (p : J→U) (s : J→R)
    (hlift : ∀F : Finset J,orbitContains G (∑i∈F,p i,∑i∈F,s i))
    (hdetect : ∀u,projected G u→(∀j,B u (p j)=0)→∃F : Finset J,u=∑i∈F,p i)
    (u : U) (r : R) (hr : orbitContains G (u,r)) (hcomm : ∀j,B u (p j)=0) :
    ∃F : Finset J,u=∑i∈F,p i ∧ r-(∑i∈F,s i)∈radicalReachable G hc := by
  obtain ⟨F,hF⟩ := hdetect u ⟨r,hr⟩ hcomm
  refine ⟨F,hF,?_⟩
  exact (central_fiber_coset G hc _ _ (hlift F) r).mp (by simpa only [←hF] using hr)

#print axioms orthogonal_subset_sum
#print axioms lifted_subset_sums
#print axioms lifted_subset_sums_radical
#print axioms lifted_detection
end
end DegeneratePauli
