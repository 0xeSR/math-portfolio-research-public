import AffineCentralAction
namespace DegeneratePauli
noncomputable section
open Equiv
variable {U R S : Type*} [Zero U] [AddCommGroup R] [AddCommGroup S]

def projected (G : Subgroup (Perm (U×R))) (u : U) : Prop := ∃r,orbitContains G (u,r)

def annihilates (G : Subgroup (Perm (U×R))) (hc : centralCommutes G) (lam : R→+S) : Prop :=
    ∀r∈radicalReachable G hc,lam r=0

theorem character_equal_on_fiber (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (lam : R→+S) (hkill : annihilates G hc lam) (u : U) (r s : R)
    (hr : orbitContains G (u,r)) (hs : orbitContains G (u,s)) : lam r=lam s := by
  have hh := hkill _ (radical_difference G hc u r s hr hs)
  rw [map_sub,sub_eq_zero] at hh
  exact hh.symm

theorem existence_fiber_potential (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (lam : R→+S) (hkill : annihilates G hc lam) :
    ∃phi : U→S,phi 0=0 ∧ ∀u r,orbitContains G (u,r)→phi u=lam r := by
  classical
  let phi : U→S := fun u=>if h:projected G u then lam (Classical.choose h) else 0
  have he (u : U) (r : R) (hr : orbitContains G (u,r)) : phi u=lam r := by
    have hp : projected G u := ⟨r,hr⟩
    simp only [phi,dif_pos hp]
    exact character_equal_on_fiber G hc lam hkill u _ _ (Classical.choose_spec hp) hr
  exact ⟨phi,by simpa using he 0 0 (orbit_zero G),he⟩

theorem potential_implies_annihilator (G : Subgroup (Perm (U×R))) (hc : centralCommutes G)
    (lam : R→+S) (phi : U→S) (h0 : phi 0=0)
    (h : ∀u r,orbitContains G (u,r)→phi u=lam r) : annihilates G hc lam := by
  intro r hr
  rw [←h 0 r hr,h0]

theorem potential_unique_on_projected (G : Subgroup (Perm (U×R))) (lam : R→+S)
    (phi psi : U→S) (hphi : ∀u r,orbitContains G (u,r)→phi u=lam r)
    (hpsi : ∀u r,orbitContains G (u,r)→psi u=lam r) (u : U) (hu : projected G u) : phi u=psi u := by
  obtain ⟨r,hr⟩ := hu
  rw [hphi u r hr,hpsi u r hr]

omit [Zero U] in
def shiftValue (lam : R→+S) (phi : U→S) (x : U×R) : S := phi x.1-lam x.2

theorem invariant_by_generators (gen : Set (Perm (U×R))) (lam : R→+S) (phi : U→S)
    (h : ∀g∈gen,∀x,orbitContains (Subgroup.closure gen) x→shiftValue lam phi (g x)=shiftValue lam phi x) :
    ∀g : Subgroup.closure gen,∀x,orbitContains (Subgroup.closure gen) x→
      shiftValue lam phi ((g:Perm (U×R)) x)=shiftValue lam phi x := by
  let G := Subgroup.closure gen
  let K : Subgroup (Perm (U×R)) :=
    {carrier := {g | g∈G ∧ ∀x,orbitContains G x→shiftValue lam phi (g x)=shiftValue lam phi x}
     one_mem' := ⟨G.one_mem,by simp⟩
     mul_mem' := by
       rintro g f ⟨hg,hg'⟩ ⟨hf,hf'⟩
       refine ⟨G.mul_mem hg hf,?_⟩
       intro x hx
       change shiftValue lam phi (g (f x))=shiftValue lam phi x
       rw [hg' _ (orbit_action G ⟨f,hf⟩ x hx),hf' _ hx]
     inv_mem' := by
       rintro g ⟨hg,hg'⟩
       refine ⟨G.inv_mem hg,?_⟩
       intro x hx
       have hx' := orbit_action G ⟨g⁻¹,G.inv_mem hg⟩ x hx
       have hh := hg' _ hx'
       simpa using hh.symm }
  have hKG : G≤K := (Subgroup.closure_le K).2 (fun g hg=>⟨Subgroup.subset_closure hg,h g hg⟩)
  intro g x hx
  exact (hKG g.property).2 x hx

#print axioms character_equal_on_fiber
#print axioms existence_fiber_potential
#print axioms potential_implies_annihilator
#print axioms potential_unique_on_projected
#print axioms invariant_by_generators
end
end DegeneratePauli
