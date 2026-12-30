import AC2Projection
import ACAsymptotic
open Classical Filter
namespace AC2Concrete
open AC2 AC2Graph AC2GraphBridge AC2Prefix AC2Projection
noncomputable section

def prefixLaw {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r)):Law (Phase r):=
  run (phaseStep pick order) (R r) (initial r)

def witness {r:ℕ}(s:Phase r):V r→ℝ:=
  if h:∃x:V r→ℝ,1≤originalEnergy x∧totalEnergy (project s) x≤3/(r:ℝ)
    then Classical.choose h else fun _=>0

def anchorChoice {r:ℕ}(s:Phase r):V r→ℝ:=
  if h:∃y:V r→ℝ,0<originalEnergy y∧originalEnergy y≤factorEnergy (project s) y
    then Classical.choose h else fun _=>0

lemma prefix_good {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g)):
    good (prefixLaw pick order):=
  run_good (phaseStep pick order) invariant (fun s _=>phase_mass pick order s)
    (fun s hs=>phase_preserves pick order hp ho s hs) (R r) (initial r) (initial_valid r)

lemma prefix_invariant {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g)):
    ∀z∈prefixLaw pick order,invariant z.1:=
  run_support (phaseStep pick order) invariant (fun s hs=>phase_preserves pick order hp ho s hs)
    (R r) (initial r) (initial_valid r)

lemma prefix_witness {r:ℕ}(hr:2≤r)(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g)):
    ∀z∈prefixLaw pick order,bad z.1→
      1≤originalEnergy (witness z.1)∧totalEnergy (project z.1) (witness z.1)≤3/(r:ℝ):=by
  intro z hz hb
  obtain ⟨g,hg1,hg2⟩:=actual_bad_witness hr z.1
      (prefix_invariant pick order hp ho z hz) (phase_finished pick order hp z hz) hb
  have he:∃x:V r→ℝ,1≤originalEnergy x∧totalEnergy (project z.1) x≤3/(r:ℝ):=⟨test g,hg1,hg2⟩
  unfold witness
  rw [dif_pos he]
  exact Classical.choose_spec he

lemma prefix_anchor {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g)):
    ∀z∈prefixLaw pick order,bad z.1→
      0<originalEnergy (anchorChoice z.1)∧originalEnergy (anchorChoice z.1)≤factorEnergy (project z.1) (anchorChoice z.1):=by
  intro z hz hb
  obtain ⟨g,hg1,hg2⟩:=actual_anchor_witness z.1 (prefix_invariant pick order hp ho z hz) hb
  have he:∃y:V r→ℝ,0<originalEnergy y∧originalEnergy y≤factorEnergy (project z.1) y:=⟨anchor g,hg1,hg2⟩
  unfold anchorChoice
  rw [dif_pos he]
  exact Classical.choose_spec he

/-- Complete actual initial graph, split-two ordered-center prefix,
and actual source continuation. The final generalized spectral interval
may be obtained from the ordinary SPD-whitened Rayleigh theorem; all
tie and legal center choices are allowed in the prefix. -/
theorem AC2_concrete_global_counterexample
    (r:ℕ)(hr:2≤r)(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g))
    (select:Selector (V r))(hselect:admissibleSelector select)(k:ℕ)
    (lo hi:ElimState (V r)→ℝ)
    (hspectral:∀z∈prefixLaw pick order,∀t∈run (adaptiveSourceStep select) k (project z.1),
      0<lo t.1∧∀y,0<originalEnergy y→
        lo t.1≤factorEnergy t.1 y/originalEnergy y∧factorEnergy t.1 y/originalEnergy y≤hi t.1):
    (1-Real.exp (-1))/2≤prob
      (bindL (prefixLaw pick order) (fun s=>run (adaptiveSourceStep select) k (project s)))
      (fun t=>(r:ℝ)/6≤hi t/lo t):=by
  exact actual_global_from_prefix (prefixLaw pick order) (prefix_good pick order hp ho)
    bad (phase_success (by omega) pick order hp ho) project
    (fun z hz=>project_valid z.1 (prefix_invariant pick order hp ho z hz))
    r (by positivity) k select hselect originalEnergy witness anchorChoice lo hi
    (prefix_witness hr pick order hp ho) (prefix_anchor pick order hp ho) hspectral

/-- Every input family has polynomially many actual undirected edges, so
the polynomial condition obstruction beats any fixed log-squared factor. -/
theorem AC2_concrete_asymptotic (C:ℝ)(hC:0<C):
    ∀ᶠ r : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ 640*r^6 → C*(Real.log m)^2 < r/6:=
  ACAsymptotic.low_budget_polylog_defeated C 640 hC (by norm_num)

/-- The initial source energy is the actual split-edge graph energy,
not a quadratic form chosen independently of the factor. -/
theorem concrete_initial_energy (r:ℕ)(x:V r→ℝ):
    totalEnergy (project (initial r)) x=originalEnergy x:=by
  rw [project_initial]
  change energy x (initialEdges r)+0=originalEnergy x
  rw [add_zero,actual_initial_energy]

/-- Every prefix step is the actual SM2.3 step on the stored multigraph
with a valid permutation of its grouped incident spokes. -/
theorem concrete_source_prefix_step {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)(ho:∀s g,(order s g).Perm (canonicalB g))
    (s:Phase r)(hs:invariant s)(hn:s.todo≠[]):
    (AC2.group (center (pick s)) (project s).edges).Perm (AC2.spokes (order s (pick s)) (A (pick s))) ∧
    mapL (phaseStep pick order s) project=
      sourceStep (project s) (center (pick s)) (AC2.spokes (order s (pick s)) (A (pick s))):=
  ⟨group_policy_perm s hs (pick s) (hp s hn) _ (ho s _),phaseStep_actual pick order s hs hn (ho s _)⟩

#print axioms concrete_initial_energy
#print axioms concrete_source_prefix_step
#print axioms AC2_concrete_global_counterexample
#print axioms AC2_concrete_asymptotic
end
end AC2Concrete
