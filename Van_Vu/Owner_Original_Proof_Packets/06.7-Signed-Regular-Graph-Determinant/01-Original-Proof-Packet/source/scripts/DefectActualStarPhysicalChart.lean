import scripts.DefectActualInsertionBlock
/-! Concrete old remote, old neighbor and new matching coordinates in
the common actual root complement. The literal toggled graph's
principal adjacency equals H-cut(old)+insert(matching) exactly. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor
  Vu.DefectActualChartRemoteCaps Vu.DefectActualStarEdgeMatrix Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualSwitchedExterior Vu.DefectActualInsertionBlock Vu.DefectActualRemoteRemainderMoment
namespace Vu.DefectActualStarPhysicalChart
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d) (r:ℕ) (hf:far G t (4*r+5))
include hf in
theorem usable (i:idx n):v G t E i∉T G t:=by
  rw [v,Vu.DefectActualAcceptedExterior.old_site];exact Vu.DefectActualAcceptedExterior.kept G t E r hf true i
abbrev exterior:=((T G t)ᶜ:Set (Fin N))
def oldF (i:idx n):exterior G t:=⟨v G t E i,usable G t E r hf i⟩
def attached (k:Fin n):exterior G t:=⟨nbr G t (E k).1 (E k).2,nbr_kept G t r hf _ _⟩
include hf in
theorem switched:
    let H:=principal G (T G t)
    let f:=oldF G t E r hf
    let u:=attached G t E r hf
    let Q:=fun x:exterior G t=>x.val
    ((toggled G.val (m G t)).adjMatrix ℂ).submatrix Q Q=H-edges f+edges (matching f u):=by
  obtain ⟨ho,hn,hw⟩:=Vu.DefectActualAcceptedExterior.physical G t E r hf
  dsimp only at hw ⊢
  have he:outsideSite (rev (m G t)) E (exterior G t) hn=matching (oldF G t E r hf) (attached G t E r hf):=by
    funext k;apply Subtype.ext;rcases k with ⟨i,b⟩;cases b <;> rfl
  rw [←he];exact hw
theorem symmetric (z:ℂ) (x y:exterior G t):green (principal G (T G t)) z x y=green (principal G (T G t)) z y x:=by
  have hs:(principal G (T G t)).transpose=principal G (T G t):=by
    ext i k;exact congrArg (fun A:Matrix (Fin N) (Fin N) ℂ=>A i.val k.val) (G.val.transpose_adjMatrix (α:=ℂ))
  have hw:=green_transpose (principal G (T G t)) z
  rw [hs] at hw;exact congrArg (fun A:Matrix (exterior G t) (exterior G t) ℂ=>A y x) hw
theorem minor_kept (z:ℂ) (x y:exterior G t):
    maskedDeletedGreen (G.val.adjMatrix ℂ) (T G t) z x.val y.val=green (principal G (T G t)) z x y:=by
  have hx:x.val∉T G t:=x.property;have hy:y.val∉T G t:=y.property
  simp only [maskedDeletedGreen,dif_pos hx,dif_pos hy,principal]
#print axioms switched
#print axioms symmetric
#print axioms minor_kept
end Vu.DefectActualStarPhysicalChart
