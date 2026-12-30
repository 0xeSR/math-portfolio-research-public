import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Pi.Basic
namespace DegeneratePauli
noncomputable section
open Equiv
variable {U R : Type*} [Zero U] [AddCommGroup R]

def shift (t : R) (x : U×R) : U×R := (x.1,x.2+t)
def orbitContains (G : Subgroup (Perm (U×R))) (x : U×R) : Prop := ∃g : G,(g:Perm (U×R)) (0,0)=x

def centralCommutes (G : Subgroup (Perm (U×R))) : Prop := ∀g : G,∀x t,(g:Perm (U×R)) (shift t x)=shift t ((g:Perm (U×R)) x)

theorem orbit_zero (G : Subgroup (Perm (U×R))) : orbitContains G (0,0) := ⟨1,rfl⟩

theorem orbit_action (G : Subgroup (Perm (U×R))) (g : G) (x : U×R) (hx : orbitContains G x) :
    orbitContains G ((g:Perm (U×R)) x) := by
  obtain ⟨h,hh⟩ := hx
  exact ⟨g*h,by change (g:Perm (U×R)) ((h:Perm (U×R)) (0,0))=(g:Perm (U×R)) x;rw [hh]⟩

theorem shift_orbit_of_radical (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (x : U×R) (t : R) (hx : orbitContains G x) (ht : orbitContains G (0,t)) :
    orbitContains G (shift t x) := by
  obtain ⟨g,hg⟩ := hx
  have he : (g:Perm (U×R)) (0,t)=shift t x := by
    have h1 : shift t ((0:U),(0:R))=((0:U),t) := by simp [shift]
    rw [←h1,hc g, hg]
  rw [←he]
  exact orbit_action G g _ ht

theorem radical_difference (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (u : U) (r s : R) (hr : orbitContains G (u,r)) (hs : orbitContains G (u,s)) :
    orbitContains G (0,s-r) := by
  obtain ⟨g,hg⟩ := hr
  have he : (g:Perm (U×R)) (0,s-r)=(u,s) := by
    have h1 : shift (s-r) ((0:U),(0:R))=((0:U),s-r) := by simp [shift]
    rw [←h1,hc g,hg]
    simp [shift,sub_eq_add_neg]
  have hx := orbit_action G g⁻¹ (u,s) hs
  have hh : ((g⁻¹:G):Perm (U×R)) (u,s)=(0,s-r) := by
    rw [←he]
    exact (g:Perm (U×R)).symm_apply_apply _
  rwa [hh] at hx

def radicalReachable (G : Subgroup (Perm (U×R))) (hc : centralCommutes G) : AddSubgroup R where
  carrier := {t | orbitContains G (0,t)}
  zero_mem' := orbit_zero G
  add_mem' := by
    intro a b ha hb
    have hh := shift_orbit_of_radical G hc (0,a) b ha hb
    exact hh
  neg_mem' := by
    intro a ha
    have hh := radical_difference G hc 0 a 0 ha (orbit_zero G)
    simpa using hh

theorem central_fiber_coset (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (u : U) (r : R) (hr : orbitContains G (u,r)) (s : R) :
    orbitContains G (u,s) ↔ s-r∈radicalReachable G hc := by
  constructor
  · exact radical_difference G hc u r s hr
  · intro hs
    have hh := shift_orbit_of_radical G hc (u,r) (s-r) hr hs
    simpa [shift,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh

theorem same_fiber_translation_iff (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (u : U) (r t : R) (hr : orbitContains G (u,r)) :
    orbitContains G (u,r+t)↔t∈radicalReachable G hc := by
  rw [central_fiber_coset G hc u r hr]
  simp

#print axioms orbit_zero
#print axioms orbit_action
#print axioms shift_orbit_of_radical
#print axioms radical_difference
#print axioms central_fiber_coset
#print axioms same_fiber_translation_iff
end
end DegeneratePauli
