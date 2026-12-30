import scripts.DefectActualNativeStarMean
import scripts.DefectActualNestedRootMinor
/-! Coordinates-free form of the new ensemble mean: the first term is
the actual root-deleted Green entry of the *accepted destination*. The
truth of the old local event forces acceptance under the always-propose
involution. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarLabels Vu.DefectActualStarSurgery Vu.DefectActualStarBoundaryFlux Vu.DefectActualCommonStarGeometry
  Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor Vu.DefectActualAssembledChart
  Vu.DefectActualCoordinateWardLift Vu.DefectActualStarPhysicalChart Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualConditionalStarDifference Vu.DefectActualFirstRootAverage Vu.DefectActualStarWitness
  Vu.DefectActualTransformedCovariance
namespace Vu.DefectActualNativeFlipScore
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def observe (s:Raw N d j) (z:ℂ) (g h:Fin j×Fin d):ℂ:=
    maskedDeletedGreen (s.1.adjMatrix ℂ) (roots s.2) z (s.2.n g.1 g.2) (s.2.n h.1 h.2)
def state (G:Graph N d) (t:Coordinates G j):AcceptedSpace N d j:=(actualChart N d j).symm ⟨G,t⟩
def localAt (G:Graph N d) (t:Coordinates G j) (r:ℕ):Prop:=
    avoids G (nonTreeCenters G.val (r+2)) t ∧ far G t (4*r+5)
def proposal (G:Graph N d) (t:Coordinates G j):Raw N d j:=(starEquiv (fun _=>True) (state G t)).val
theorem move (G:Graph N d) (t:Coordinates G j) (r:ℕ) (hf:far G t (4*r+5)):
    proposal G t=flip (G.val,m G t):=by
  have hw:=Vu.DefectActualStarChartAcceptance.valid_destination G t r hf
  change (starMove (fun _:Raw N d j=>True) (state G t)).val=_
  have hg:(fun _:Raw N d j=>True) (state G t).val ∧ (fun _:Raw N d j=>True) (flip (state G t).val) ∧ valid (flip (state G t).val):=⟨trivial,trivial,hw⟩
  unfold starMove;rw [dif_pos hg];rfl

theorem entry (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d) (r:ℕ) (hf:far G t (4*r+5))
    (i k:Fin n) (z:ℂ):
    observe (proposal G t) z (E i) (E k)=
    green (((toggled G.val (m G t)).adjMatrix ℂ).submatrix
      (Subtype.val : exterior G t→Fin N) (Subtype.val : exterior G t→Fin N)) z
      (oldF G t E r hf (i,true)) (oldF G t E r hf (k,true)):=by
  rw [move G t r hf]
  let p:=oldF G t E r hf (i,true)
  let q:=oldF G t E r hf (k,true)
  change maskedDeletedGreen _ (T G t) z p.val q.val=_
  have h₁:p.val∉T G t:=p.property
  have h₂:q.val∉T G t:=q.property
  simp only [maskedDeletedGreen,dif_pos h₁,dif_pos h₂]
  exact Vu.DefectActualNestedRootMinor.kernel_instance _ z p q
theorem score_eq (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d) (r:ℕ) (η:ℝ) (i k:Fin n):
    fullScore G E η r i k t=if localAt G t r then
      ‖observe (proposal G t) ((η:ℂ)*Complex.I) (E i) (E k)-transformed G η
       (Vu.DefectUniformGraphEndpoint.cavityU d η) true true (t.2.2 (E i).1 (E i).2) (t.2.2 (E k).1 (E k).2)‖^2 else 0:=by
  let U:=split G E t
  have ht:chart G E U.1 U.2=t:=(split G E).symm_apply_apply _
  have per(o:RootOrder G j)(e:Vu.DefectActualRemoteProfileMoment.sample G n):
      Vu.DefectActualConditionalStarDifference.score G E o η r i k e=
        if localAt G (chart G E o e) r then
          ‖observe (proposal G (chart G E o e)) ((η:ℂ)*Complex.I) (E i) (E k)-
           transformed G η (Vu.DefectUniformGraphEndpoint.cavityU d η) true true (e i) (e k)‖^2 else 0:=by
    by_cases hp:event G E o r e
    · have hl:localAt G (chart G E o e) r:=hp
      rw [Vu.DefectActualConditionalStarDifference.score,dif_pos hp,if_pos hl,entry G (chart G E o e) E r hp.2 i k]
    · have hl:¬localAt G (chart G E o e) r:=hp
      rw [Vu.DefectActualConditionalStarDifference.score,dif_neg hp,if_neg hl]
  have w:=per U.1 U.2
  rw [ht] at w
  exact w
#print axioms move
#print axioms entry
#print axioms score_eq
end Vu.DefectActualNativeFlipScore
