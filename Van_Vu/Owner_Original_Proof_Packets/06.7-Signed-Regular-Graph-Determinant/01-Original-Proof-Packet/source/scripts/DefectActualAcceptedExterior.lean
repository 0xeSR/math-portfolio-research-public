import scripts.DefectActualStarChartAcceptance
/-! Literal switched root-principal adjacency on the true original
pre-move mark law given only the budgeted far-anchor event. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance Vu.DefectActualStarLabels
  Vu.DefectActualStarChartAcceptance Vu.DefectActualCommonStarGeometry Vu.DefectActualStarEdgeMatrix
  Vu.DefectActualStarRestrictedAdjacency Vu.DefectActualSwitchedExterior Vu.DefectActualManyEdgeCompletion
namespace Vu.DefectActualAcceptedExterior
variable {N d j n:ℕ}
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d)
def head (v:Bool) (k:Fin n):Port d j:=((E k).1,(E k).2,v)
theorem head_inj (v:Bool):Function.Injective (head E v):=by
  intro k l h;apply E.injective;exact Prod.ext (congrArg (fun p:Port d j=>p.1) h) (congrArg (fun p:Port d j=>p.2.1) h)
def endpoint (v:Bool) (i:idx n):Fin N:=if i.2 then right G t (head E v i.1) else left G t (.inr (E i.1))
theorem old_site:chartSite (m G t) E=endpoint G t E true:=by funext i;rcases i with ⟨k,b⟩;cases b <;> rfl
theorem new_site:chartSite (rev (m G t)) E=endpoint G t E false:=by funext i;rcases i with ⟨k,b⟩;cases b <;> rfl
variable (r₀:ℕ) (hf:far G t (4*r₀+5))
include hf in
theorem inj (v:Bool):Function.Injective (endpoint G t E v):=by
  rintro ⟨i,b⟩ ⟨k,c⟩ h;cases b <;> cases c <;> simp only [endpoint,Bool.false_eq_true,if_false,if_true] at h
  · have he:=E.injective (Sum.inr.inj (left_inj G t r₀ hf h));subst k;rfl
  · exact (left_right G t r₀ hf _ _ h).elim
  · exact (left_right G t r₀ hf _ _ h.symm).elim
  · have he:=head_inj E v (right_inj G t r₀ hf h);subst k;rfl
include hf in
theorem kept (v:Bool) (k:idx n):endpoint G t E v k∉roots (m G t):=by
  rintro ⟨i,hh⟩;rcases k with ⟨a,b⟩;cases b
  · exact (show (Sum.inl i:Label d j)≠.inr (E a) by simp) (left_inj G t r₀ hf hh)
  · exact left_right G t r₀ hf (.inl i) (head E v a) hh
include hf in
theorem physical:
    ∃(ho:∀k,chartSite (m G t) E k∉roots (m G t)) (hn:∀k,chartSite (rev (m G t)) E k∉roots (m G t)),
      let S:=(roots (m G t))ᶜ
      let f:S→Fin N:=Subtype.val
      ((toggled G.val (m G t)).adjMatrix ℂ).submatrix f f=(G.val.adjMatrix ℂ).submatrix f f-
        edges (outsideSite (m G t) E S ho)+edges (outsideSite (rev (m G t)) E S hn):=by
  have ho:∀k,chartSite (m G t) E k∉roots (m G t):=by rw [old_site];exact kept G t E r₀ hf true
  have hn:∀k,chartSite (rev (m G t)) E k∉roots (m G t):=by rw [new_site];exact kept G t E r₀ hf false
  exact ⟨ho,hn,Vu.DefectActualSwitchedExterior.actual G.val (m G t) E (old_present _ _ (pack G t).property)
    (fresh G t r₀ hf) (by rw [old_site];exact inj G t E r₀ hf true) (by rw [new_site];exact inj G t E r₀ hf false) ho hn⟩
#print axioms inj
#print axioms kept
#print axioms physical
end Vu.DefectActualAcceptedExterior
