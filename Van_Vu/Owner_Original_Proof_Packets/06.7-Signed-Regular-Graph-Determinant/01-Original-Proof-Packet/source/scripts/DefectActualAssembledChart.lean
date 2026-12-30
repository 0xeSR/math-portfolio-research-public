import scripts.DefectActualCoordinateWardLift
import scripts.DefectActualStarInsertedCorrection
import scripts.DefectActualRightColumn
/-! Fix a single sampled root order and expose its iid remote edge
coordinates. This identifies the actual star-switch's exterior, terminals,
root neighbors and source caps with the physical moment estimates. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor
  Vu.DefectActualChartRemoteCaps Vu.DefectActualStarEdgeMatrix Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualStarPhysicalChart Vu.DefectActualRemoteRemainderMoment Vu.DefectActualCoordinateWardLift
  Vu.DefectActualRemoteProfileMoment
namespace Vu.DefectActualAssembledChart
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (o:RootOrder G j)
def chart (e:sample G n):Coordinates G j:=(split G E).symm (o,e)
def neighbor (p:Fin n):Fin N:=(o.2 (E p).1 (E p).2).val
def usableNeighbors:Prop:=∀p,neighbor G E o p∉rootSet o
def y (ho:usableNeighbors G E o) (p:Fin n):((rootSet o)ᶜ:Set (Fin N)):=⟨neighbor G E o p,ho p⟩
theorem roots_eq (e:sample G n):T G (chart G E o e)=rootSet o:=rfl
theorem remote_eq (e:sample G n) (p:idx n):v G (chart G E o e) E p=site G e p:=by
  rcases p with ⟨p,b⟩;cases b <;>
    simp [v,chartSite,m,pack,chart,split,site,Vu.DefectOrientedCovariance.endpoint]; rw [show ((E p).1,(E p).2)=E p from rfl,E.symm_apply_apply]
theorem neighbor_eq (e:sample G n) (p:Fin n):nbr G (chart G E o e) (E p).1 (E p).2=neighbor G E o p:=rfl
variable (e:sample G n) (r:ℕ) (hf:far G (chart G E o e) (4*r+5))
include hf in
theorem kept_remote:kept G (rootSet o) e:=by
  intro p;rw [←remote_eq G E o e p];exact usable G (chart G E o e) E r hf p
include hf in
theorem usable_nbr:usableNeighbors G E o:=fun p=>nbr_kept G (chart G E o e) r hf (E p).1 (E p).2
include hf in
theorem f_eq:oldF G (chart G E o e) E r hf=keptSite G (rootSet o) e (kept_remote G E o e r hf):=by
  funext p;exact Subtype.ext (remote_eq G E o e p)
include hf in
theorem y_eq (ho:usableNeighbors G E o):attached G (chart G E o e) E r hf=y G E o ho:=rfl
theorem masked_eq (η:ℝ) (p q:idx n):masked G (rootSet o) η e p q=
    maskedDeletedGreen (G.val.adjMatrix ℂ) (T G (chart G E o e)) ((η:ℂ)*Complex.I)
      (v G (chart G E o e) E p) (v G (chart G E o e) E q):=by
  rw [remote_eq,remote_eq];rfl
#print axioms roots_eq
#print axioms f_eq
#print axioms y_eq
#print axioms masked_eq
end Vu.DefectActualAssembledChart
