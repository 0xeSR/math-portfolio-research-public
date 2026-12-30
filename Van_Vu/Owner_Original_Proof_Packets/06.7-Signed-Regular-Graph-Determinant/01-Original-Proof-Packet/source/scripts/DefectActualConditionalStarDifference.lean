import scripts.DefectActualAssembledChart
import scripts.DefectActualPhysicalCrossMean
/-! Compare the literal switched resolvent on the common root complement,
for one fixed old graph and root order, to the unconditioned original
two-edge linear observable. The threshold is checked on the source and
geometric event, not taken as an extra switched-graph input. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor
  Vu.DefectActualChartRemoteCaps Vu.DefectActualStarEdgeMatrix Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualStarPhysicalChart Vu.DefectActualRemoteRemainderMoment Vu.DefectActualCoordinateWardLift
  Vu.DefectActualRemoteProfileMoment Vu.DefectActualAssembledChart Vu.DefectActualStarWitness
  Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
  Vu.DefectActualTransformedCovariance
namespace Vu.DefectActualConditionalStarDifference
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (o:RootOrder G j)
def event (r:ℕ) (e:sample G n):Prop:=
  avoids G (nonTreeCenters G.val (r+2)) (chart G E o e) ∧ far G (chart G E o e) (4*r+5)
def score (η:ℝ) (r:ℕ) (i k:Fin n) (e:sample G n):ℝ:=
  if hb:event G E o r e then
    let t:=chart G E o e
    let A:=((toggled G.val (m G t)).adjMatrix ℂ).submatrix
      (Subtype.val : exterior G t→Fin N) (Subtype.val : exterior G t→Fin N)
    let f:=oldF G t E r hb.2
    ‖green A ((η:ℂ)*Complex.I) (f (i,true)) (f (k,true))-
      transformed G η (Vu.DefectUniformGraphEndpoint.cavityU d η) true true (e i) (e k)‖^2 else 0
variable (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1)
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "δ" => err d r η (error a C d N l (param d η))
local notation "η₁" => Vu.DefectActualRootSchurComparison.loss (rootSet o) m₀ δ
local notation "cₙ" => (Fintype.card (idx n):ℝ)
local notation "κ" => Vu.DefectActualInsertionBlock.cap n η₁ (8*cₙ*η₁)
local notation "t₀" => Vu.DefectUniformGraphEndpoint.cavityU d η
set_option maxHeartbeats 800000 in
include hr hR hg hz hη in
theorem pointwise (ho:usableNeighbors G E o) (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1)
    (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2) (hL:0≤η₁) (sm:8*cₙ*η₁≤1) (hκ:0≤κ) (tiny:cₙ*κ≤1/8)
    (i k:Fin n) (e:sample G n):
    score G E o η r i k e≤
     2*Vu.DefectActualPhysicalCrossMean.score G (rootSet o) η t₀ (event G E o r) i k true true e+
     (128*cₙ*κ^2)*Vu.DefectActualRightColumn.score G (rootSet o) η (y G E o ho) (event G E o r) k e:=by
  let t:=chart G E o e
  by_cases hb:event G E o r e
  · have hf:=hb.2
    have hk:=kept_remote G E o e r hf
    let F:=oldF G t E r hf
    let A:=((toggled G.val (m G t)).adjMatrix ℂ).submatrix
      (Subtype.val : exterior G t→Fin N) (Subtype.val : exterior G t→Fin N)
    let D:=green (principal G (T G t)-edges F) z₀ (F (i,true)) (F (k,true))
    let X:=green A z₀ (F (i,true)) (F (k,true))
    let L:=transformed G η t₀ true true (e i) (e k)
    let W:=Vu.DefectActualRightColumn.score G (rootSet o) η (y G E o ho) (event G E o r) k e
    have hw:=Vu.DefectActualStarInsertedCorrection.physical G t E hd η hη a C r l R hr hR hg hb.1 hf hz hr1 hδ h1 small hL sm hκ tiny i k
    have h0:‖X-D‖^2≤64*cₙ*κ^2*W:=by
      dsimp only at hw
      dsimp only [X,D,W,A]
      simp only [Vu.DefectActualRightColumn.score,Vu.DefectActualRightColumn.score.Qnorm,dif_pos hk,if_pos hb]
      simpa only [t,F,f_eq G E o e r hf,y_eq G E o e r hf ho] using hw
    have hp:Vu.DefectActualPhysicalCrossMean.score G (rootSet o) η t₀ (event G E o r) i k true true e=‖D-L‖^2:=by
      simp only [Vu.DefectActualPhysicalCrossMean.score,dif_pos hk,if_pos hb,D,L,F,t,f_eq G E o e r hf,roots_eq G E o e]
    have hscore:score G E o η r i k e=‖X-L‖^2:=by simp only [score,dif_pos hb];rfl
    rw [hscore,hp]
    have h:=Vu.DefectActualPuncturedCrossMoment.square_add (D-L) (X-L)
    rw [show (D-L)-(X-L)=D-X by abel,norm_sub_rev D X] at h
    exact h.trans (add_le_add_left ((mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)) _)
  · by_cases hk:kept G (rootSet o) e
    · simp only [score,Vu.DefectActualPhysicalCrossMean.score,Vu.DefectActualRightColumn.score,
        dif_neg hb,dif_pos hk,if_neg hb,mul_zero,add_zero,le_refl]
    · simp only [score,Vu.DefectActualPhysicalCrossMean.score,Vu.DefectActualRightColumn.score,
        dif_neg hb,dif_neg hk,mul_zero,add_zero,le_refl]
#print axioms pointwise
end Vu.DefectActualConditionalStarDifference
