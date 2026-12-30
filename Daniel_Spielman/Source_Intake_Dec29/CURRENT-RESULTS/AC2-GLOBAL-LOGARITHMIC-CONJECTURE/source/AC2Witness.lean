import AC2Concrete
open Classical
namespace AC2Witness
open AC2 AC2Graph AC2Prefix AC2Projection AC2Concrete
noncomputable section

/-- Two actual test energies certify the universal-scale condition obstruction without
any hypothesis about the existence or values of spectral extrema. For a completed
factor with common nullspace this implies the generalized condition number bound
by the standard Rayleigh theorem; if rank is lost, it is already a failed preconditioner. -/
def badEnergy {r:ℕ}(t:ElimState (V r)):Prop :=
    ∃ x a : V r→ℝ, 1≤originalEnergy x ∧ factorEnergy t x≤6/(r:ℝ) ∧
      0<originalEnergy a ∧ originalEnergy a≤factorEnergy t a

theorem actual_energy_witness_probability
    (r:ℕ)(hr:2≤r)(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g))
    (select:Selector (V r))(hselect:admissibleSelector select)(k:ℕ):
    (1-Real.exp (-1))/2≤prob
      (bindL (prefixLaw pick order) (fun s=>run (adaptiveSourceStep select) k (project s))) badEnergy:=by
  let D:=prefixLaw pick order
  let F:=fun s=>run (adaptiveSourceStep select) k (project s)
  have hD:good D:=prefix_good pick order hp ho
  have hP:1-Real.exp (-1)≤prob D bad:=phase_success (by omega) pick order hp ho
  have hstate:∀z∈D,validState (project z.1):=fun z hz=>project_valid z.1 (prefix_invariant pick order hp ho z hz)
  have hFg:∀z∈D,good (F z.1):=fun z hz=>
    run_good _ validState (adaptive_good select hselect) (adaptive_valid select hselect) k _ (hstate z hz)
  have hlocal:∀z∈D,bad z.1→1/2≤prob (F z.1) badEnergy:=by
    intro z hz hb
    obtain ⟨hL,hsmall⟩:=prefix_witness hr pick order hp ho z hz hb
    obtain ⟨hA,hAe⟩:=prefix_anchor pick order hp ho z hz hb
    have hw:=actual_continuation_half select hselect k (project z.1) (hstate z hz)
      (witness z.1) r (by positivity) hsmall
    refine hw.trans (prob_mono _ (hFg z hz) _ _ ?_)
    intro t ht he
    have hmono:=actual_continuation_factor_mono select hselect k (project z.1) (hstate z hz) (anchorChoice z.1) t ht
    exact ⟨witness z.1,anchorChoice z.1,hL,he,hA,hAe.trans hmono⟩
  have hJ:=prob_bind_lower D hD F hFg bad badEnergy (1/2) hlocal
  exact (show (1-Real.exp (-1))/2≤prob D bad*(1/2) by linarith).trans hJ

theorem badEnergy_implies_condition {r:ℕ}(hr:2≤r)(t:ElimState (V r))(lo hi:ℝ)
    (hb:badEnergy t)(hlo:0<lo)
    (hquot:∀y,0<originalEnergy y→lo≤factorEnergy t y/originalEnergy y∧factorEnergy t y/originalEnergy y≤hi):
    (r:ℝ)/6≤hi/lo:=by
  obtain ⟨x,a,hx,hsmall,ha,hanchor⟩:=hb
  exact actual_factor_condition_witness originalEnergy t x a lo hi r (by positivity)
    hx hsmall ha hanchor hlo hquot

#print axioms actual_energy_witness_probability
#print axioms badEnergy_implies_condition
end
end AC2Witness
