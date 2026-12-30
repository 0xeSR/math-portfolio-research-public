import AC2Concrete
import AC2Order
open Classical Filter
namespace AC2Final
open AC2 AC2Graph AC2Prefix AC2Projection AC2Concrete AC2Order
noncomputable section

/-- The actual factor has a low Rayleigh quotient and an anchor quotient
at least one, with respect to the actual connected input graph. -/
def WitnessEvent {r:ℕ}(s:ElimState (V r)):Prop:=
    ∃x y:V r→ℝ,1≤originalEnergy x ∧ factorEnergy s x≤6/(r:ℝ) ∧
      0<originalEnergy y∧originalEnergy y≤factorEnergy s y

/-- Spectral comparison with an arbitrary positive scaling. For a
connected input and source connected factor, the smallest possible
condition ratio in this definition is the generalized condition number.
The formula also detects a singular or rank-deficient factor. -/
def RelativeBound {V:Type*}(L F:(V→ℝ)→ℝ)(κ:ℝ):Prop:=
  ∃a:ℝ,0<a∧∀x,a*L x≤F x∧F x≤κ*a*L x

lemma witness_condition {r:ℕ}(hr:2≤r)(s:ElimState (V r))(hw:WitnessEvent s):
    ∀κ:ℝ,RelativeBound originalEnergy (factorEnergy s) κ→(r:ℝ)/6≤κ:=by
  intro κ hκ
  obtain ⟨a,ha,h⟩:=hκ
  obtain ⟨x,y,hx,hFx,hy,hFy⟩:=hw
  have hax: a≤a*originalEnergy x:=by nlinarith [mul_le_mul_of_nonneg_left hx ha.le]
  have hale:a≤6/(r:ℝ):=(hax.trans (h x).1).trans hFx
  have hak:1≤κ*a:=by
    have hh:=hFy.trans (h y).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤originalEnergy y by exact hy.le)]
  have hκpos:0≤κ:=by
    by_contra! hn
    have :=mul_neg_of_neg_of_pos hn ha
    linarith
  have hh:1≤κ*(6/(r:ℝ)):=hak.trans (mul_le_mul_of_nonneg_left hale hκpos)
  rw [←mul_div_assoc] at hh
  have hrpos:0<(r:ℝ):=by positivity
  have hh':(r:ℝ)≤κ*6:=by linarith [(le_div_iff₀ hrpos).mp hh]
  linarith

/-- No generalized-eigenvalue hypothesis is assumed. The actual source
factorization fails every scaled spectral comparison of ratio below r/6
with the explicit constant probability (1-exp(-1))/2. -/
theorem AC2_actual_source_witness
    (r:ℕ)(hr:2≤r)(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g))
    (select:Selector (V r))(hselect:admissibleSelector select)(k:ℕ):
    (1-Real.exp (-1))/2≤
      prob (bindL (prefixLaw pick order) (fun s=>run (adaptiveSourceStep select) k (project s))) WitnessEvent:=by
  let D:=prefixLaw pick order
  let F (s:Phase r):Law (ElimState (V r)):=run (adaptiveSourceStep select) k (project s)
  have hD:good D:=prefix_good pick order hp ho
  have hC:1-Real.exp (-1)≤prob D bad:=phase_success (by omega) pick order hp ho
  have hI:∀z∈D,invariant z.1:=prefix_invariant pick order hp ho
  have hFg:∀z∈D,good (F z.1):=by
    intro z hz
    exact run_good _ validState (adaptive_good select hselect) (adaptive_valid select hselect)
      k (project z.1) (project_valid z.1 (hI z hz))
  have hlocal:∀z∈D,bad z.1→1/2≤prob (F z.1) WitnessEvent:=by
    intro z hz hb
    have hv:=project_valid z.1 (hI z hz)
    obtain ⟨hL,hsmall⟩:=prefix_witness hr pick order hp ho z hz hb
    obtain ⟨hA,hA'⟩:=prefix_anchor pick order hp ho z hz hb
    have hw:=actual_continuation_half select hselect k (project z.1) hv
        (witness z.1) r (by positivity) hsmall
    refine hw.trans (prob_mono _ (hFg z hz) _ _ ?_)
    intro t ht henergy
    have ha:=hA'.trans (actual_continuation_factor_mono select hselect k (project z.1) hv
      (anchorChoice z.1) t ht)
    exact ⟨witness z.1,anchorChoice z.1,hL,henergy,hA,ha⟩
  have hJ:=prob_bind_lower D hD F hFg bad WitnessEvent (1/2) hlocal
  exact (show (1-Real.exp (-1))/2≤prob D bad*(1/2) by linarith).trans hJ

theorem AC2_global_polylog_counterexample
    (r:ℕ)(hr:2≤r)(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g))
    (select:Selector (V r))(hselect:admissibleSelector select)(k:ℕ)(κ:ℝ)(hκ:κ<(r:ℝ)/6):
    (1-Real.exp (-1))/2≤
      prob (bindL (prefixLaw pick order) (fun s=>run (adaptiveSourceStep select) k (project s)))
        (fun t=>¬RelativeBound originalEnergy (factorEnergy t) κ):=by
  let D:=prefixLaw pick order
  let F (s:Phase r):Law (ElimState (V r)):=run (adaptiveSourceStep select) k (project s)
  have hD:=prefix_good pick order hp ho
  have hI:=prefix_invariant pick order hp ho
  have hFg:∀z∈D,good (F z.1):=by
    intro z hz
    exact run_good _ validState (adaptive_good select hselect) (adaptive_valid select hselect) k
      (project z.1) (project_valid z.1 (hI z hz))
  refine (AC2_actual_source_witness r hr pick order hp ho select hselect k).trans ?_
  apply prob_mono _ (good_bind D hD F hFg)
  intro z hz hw hrel
  exact not_le_of_gt hκ (witness_condition hr z.1 hw κ hrel)

#print axioms witness_condition
#print axioms AC2_actual_source_witness
#print axioms AC2_global_polylog_counterexample
end
end AC2Final
