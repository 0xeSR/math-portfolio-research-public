import FiberPotential
import Mathlib.Tactic.Abel
namespace DegeneratePauli
noncomputable section
open Equiv
variable {U R S I : Type*} [AddCommGroup U] [AddCommGroup R] [AddCommGroup S]

def affineGroup (p : I→U) (s : I→R) (active : I→U→Bool)
    (hp : ∀i,p i+p i=0) (hs : ∀i,s i+s i=0) (ha : ∀i u,active i (u+p i)=active i u) : Subgroup (Perm (U×R)) :=
    Subgroup.closure (Set.range (fun i=>affineMovePerm (p i) (s i) (active i) (hp i) (hs i) (ha i)))

theorem affineGroup_central (p : I→U) (s : I→R) (active : I→U→Bool)
    (hp : ∀i,p i+p i=0) (hs : ∀i,s i+s i=0) (ha : ∀i u,active i (u+p i)=active i u) :
    centralCommutes (affineGroup p s active hp hs ha) := generated_affine_central p s active hp hs ha

theorem affine_potential_iff (p : I→U) (s : I→R) (active : I→U→Bool)
    (hp : ∀i,p i+p i=0) (hs : ∀i,s i+s i=0) (ha : ∀i u,active i (u+p i)=active i u) (lam : R→+S) :
    annihilates (affineGroup p s active hp hs ha) (affineGroup_central p s active hp hs ha) lam ↔
    ∃phi : U→S,phi 0=0 ∧ ∀i u,projected (affineGroup p s active hp hs ha) u→active i u=true→phi (u+p i)=phi u+lam (s i) := by
  let G := affineGroup p s active hp hs ha
  have hc : centralCommutes G := affineGroup_central p s active hp hs ha
  constructor
  · intro hkill
    obtain ⟨phi,h0,hphi⟩ := existence_fiber_potential G hc lam hkill
    refine ⟨phi,h0,?_⟩
    intro i u hu hactive
    obtain ⟨r,hr⟩ := hu
    have hg : affineMovePerm (p i) (s i) (active i) (hp i) (hs i) (ha i)∈G := Subgroup.subset_closure ⟨i,rfl⟩
    have hh := orbit_action G ⟨_,hg⟩ (u,r) hr
    change orbitContains G (affineMove (p i) (s i) (active i) (u,r)) at hh
    rw [affineMove,if_pos hactive] at hh
    rw [hphi _ _ hh,hphi _ _ hr,map_add]
  · rintro ⟨phi,h0,hphi⟩
    apply potential_implies_annihilator G hc lam phi h0
    intro u r hreach
    obtain ⟨g,hg⟩ := hreach
    have hinv := invariant_by_generators (Set.range (fun i=>affineMovePerm (p i) (s i) (active i) (hp i) (hs i) (ha i))) lam phi
      (by
        rintro f ⟨i,rfl⟩ x hx
        rcases x with ⟨v,t⟩
        change shiftValue lam phi (affineMove (p i) (s i) (active i) (v,t))=shiftValue lam phi (v,t)
        by_cases hh : active i v=true
        · rw [affineMove,if_pos hh]
          change phi (v+p i)-lam (t+s i)=phi v-lam t
          rw [hphi i v ⟨t,hx⟩ hh,map_add]
          abel
        · rw [affineMove,if_neg hh]) g (0,0) (orbit_zero G)
    rw [hg] at hinv
    change phi u-lam r=phi 0-lam 0 at hinv
    rw [h0,map_zero,sub_zero,sub_eq_zero] at hinv
    exact hinv

#print axioms affineGroup_central
#print axioms affine_potential_iff
end
end DegeneratePauli
