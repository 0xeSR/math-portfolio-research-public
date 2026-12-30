import scripts.DefectActualStarLabels
/-! Unconditional chart acceptance and literal exterior for every
far-anchor sample, a single event with a previously checked actual
probability bound. No separate distinct-port or simplicity premise. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance Vu.DefectActualStarLabels
  Vu.DefectActualCommonStarGeometry Vu.DefectActualStarEdgeMatrix Vu.DefectActualStarRestrictedAdjacency
namespace Vu.DefectActualStarChartAcceptance
variable {N d j n:ℕ}
theorem ports (M:Marks N d j) (hl:∀p q,l M p≠r M q) (hr:Function.Injective (r M)):simplePorts M:=by
  refine ⟨fun p=>hl p p,?_⟩
  intro p q he
  rcases Sym2.eq_iff.mp he with h|h
  · exact hr h.2
  · exact (hl p q h.1).elim
variable (G:Graph N d) (t:Coordinates G j) (r₀:ℕ) (hf:far G t (4*r₀+5))
include hf in
theorem simple: simplePorts (m G t) ∧ simplePorts (rev (m G t)):=by
  refine ⟨ports _ (fun p q=>by rw [left_eq];exact left_right G t r₀ hf _ q) (right_inj G t r₀ hf),?_⟩
  apply ports
  · intro p q;rw [right_rev]
    change l (m G t) p≠right G t (mate q)
    rw [left_eq];exact left_right G t r₀ hf (home p) (mate q)
  · intro p q h;rw [right_rev,right_rev] at h
    simpa only [mate_mate] using congrArg mate (right_inj G t r₀ hf h)
include hf in
theorem fresh:∀v w,(fam (rev (m G t))).Adj v w → ¬G.val.Adj v w:=by
  intro v w h
  obtain ⟨⟨p,hp⟩,_⟩:=(SimpleGraph.fromEdgeSet_adj (Set.range (key (rev (m G t))))).1 h
  have hfar:(1:ℕ∞)<G.val.edist (l (rev (m G t)) p) (r (rev (m G t)) p):=by
    rw [right_rev]
    exact distal G t r₀ hf (home p) (home (mate p)) (home_ne p) _ _ (by change G.val.edist (left G t (home p)) (l (m G t) p)≤1;rw [left_eq];simp)
      (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t (mate p)).symm).le
  have no:¬G.val.Adj (l (rev (m G t)) p) (r (rev (m G t)) p):=fun hh=>not_lt_of_ge (SimpleGraph.edist_eq_one_iff_adj.mpr hh).le hfar
  rcases Sym2.eq_iff.mp hp with hh|hh
  · simpa only [←hh.1,←hh.2] using no
  · intro hh';apply no;simpa only [hh.1,hh.2] using hh'.symm
include hf in
theorem valid_destination:valid (flip (G.val,m G t)):=by
  apply destination_valid G.val (m G t) G.property (pack G t).property (simple G t r₀ hf).1 (simple G t r₀ hf).2 (fresh G t r₀ hf)
  intro i k v he
  have hh:(i,k,true)=(i,v,true):=right_inj G t r₀ hf (show right G t (i,k,true)=right G t (i,v,true) from he)
  exact congrArg (fun p:Port d j=>p.2.1) hh
#print axioms simple
#print axioms fresh
#print axioms valid_destination
end Vu.DefectActualStarChartAcceptance
