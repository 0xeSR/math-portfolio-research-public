import scripts.DefectActualBondSelfEnergy
import scripts.DefectActualPuncturedOwnLaw
import scripts.DefectActualStarEdgeMatrix
/-! Identify the exact selector subtraction used in the edge moment
with the literal edge-removal graph used in the Schur recursion; both
orientations, diagonals and offdiagonals are the same inverse. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarEdgeMatrix Vu.DefectActualStarDegreeBalance Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualSameMateMean Vu.DefectActualRegularSwitchLaw Vu.DefectActualCappedEdgeMoment
  Vu.DefectActualBondSelfEnergy Vu.DefectActualGraphCavityPivot
  Vu.DefectActualPairedEntryCap Vu.DefectActualHYMarkedDeletion
namespace Vu.DefectActualBondGraphIdentity
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem inj (G:Graph N d) (e:OrientedEdge G):Function.Injective (site e):=by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hij:i=j:=Subsingleton.elim _ _
  subst j
  rcases b with _|_ <;> rcases c with _|_ <;> first | rfl | exact False.elim (e.2.property.ne he) | exact False.elim (e.2.property.ne he.symm)
theorem marked (G:Graph N d) (e:OrientedEdge G):markedGraph (site e)=SimpleGraph.edge e.1 e.2.val:=by
  unfold markedGraph familyGraph SimpleGraph.edge
  congr 1
  ext x;constructor
  · rintro ⟨i,rfl⟩;rfl
  · intro h;exact ⟨0,h.symm⟩
theorem matrix (G:Graph N d) (e:OrientedEdge G):
    (cutG G.val e.1 e.2.val).adjMatrix ℂ=G.val.adjMatrix ℂ-edges (site e):=by
  rw [actual_matrix _ (inj G e),marked G e]
  ext x y
  have hle:SimpleGraph.edge e.1 e.2.val≤G.val:=by
    intro v w h
    rcases (SimpleGraph.edge_adj _ _ v w).mp h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact e.2.property
    · exact e.2.property.symm
  simp only [cutG,SimpleGraph.adjMatrix_apply,SimpleGraph.sdiff_adj,Matrix.sub_apply]
  by_cases he:(SimpleGraph.edge e.1 e.2.val).Adj x y
  · simp [he,hle he]
  · simp [he]
theorem off (G:Graph N d) (e:OrientedEdge G) (η:ℝ):
    cutR G ((η:ℂ)*Complex.I) e.1 e.2.val e.1 e.2.val=cavity G e η:=by
  rw [cutR,matrix G e]
  exact Vu.DefectActualPuncturedOwnLaw.edge_eq G e η
theorem model (G:Graph N d) (e:OrientedEdge G) (η:ℝ) (hη:0<η) (hd:3≤d) (r l R:ℕ) (ε:ℝ)
    (hg:OldGood G η (site e) r l R ε) (hs:2*(2*err d r η ε)≤1/2) (i j:I 1):
    ‖cutR G ((η:ℂ)*Complex.I) e.1 e.2.val (site e i) (site e j)-
      (if i=j then Vu.DefectKestenMcKayCavityGlue.g d η else 0)‖≤16*err d r η ε:=by
  rw [cutR,matrix G e]
  have hc:(Fintype.card (I 1):ℝ)=2:=by norm_num [I,Fintype.card_prod]
  have hw:=actual_remote_family G hd η hη (site e) r l R ε hg (by simpa only [hc] using hs) i j
  rw [hc] at hw
  exact hw.trans_eq (by ring)
#print axioms matrix
#print axioms off
#print axioms model
end Vu.DefectActualBondGraphIdentity
