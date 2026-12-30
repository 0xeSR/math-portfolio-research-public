import scripts.DefectActualStarInsertedModel
/-! Literal sharp reinsertion defect on the corrected, toggled random
graph. The physical a/a entry is compared to the pre-insertion
multi-edge cut. Its squared discrepancy costs the squared small left
leg times the actual b/a and n/a right-column energies. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor
  Vu.DefectActualChartRemoteCaps Vu.DefectActualStarEdgeMatrix Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualStarPhysicalChart Vu.DefectActualInsertionBlock Vu.DefectActualRemoteRemainderMoment
  Vu.DefectActualStarWitness Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
namespace Vu.DefectActualStarInsertedCorrection
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d)
  (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (hf:far G t (4*r+5))
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "δ" => err d r η (error a C d N l (param d η))
local notation "η₁" => loss (T G t) m₀ δ
local notation "cₙ" => (Fintype.card (idx n):ℝ)
local notation "F" => oldF G t E r hf
local notation "U" => attached G t E r hf
local notation "M₀" => principal G (T G t)
local notation "H₀" => (M₀-edges F)
local notation "newF" => matching F U
local notation "D₀" => (8*cₙ*η₁)
local notation "κ" => Vu.DefectActualInsertionBlock.cap n η₁ D₀

set_option maxHeartbeats 800000 in
include hr hR hg ha hf hz hη in
theorem physical (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (hL:0≤η₁) (sm:8*cₙ*η₁≤1) (hκ:0≤κ) (tiny:cₙ*κ≤1/8) (i k:Fin n):
    let q:=fun x:exterior G t=>x.val
    let A:=((toggled G.val (m G t)).adjMatrix ℂ).submatrix q q
    ‖green A z₀ (F (i,true)) (F (k,true))-green H₀ z₀ (F (i,true)) (F (k,true))‖^2≤
      64*cₙ*κ^2*((∑p:Fin n,‖green H₀ z₀ (U p) (F (k,true))‖^2)+
                    ∑p:Fin n,‖green H₀ z₀ (F (p,false)) (F (k,true))‖^2):=by
  intro q A
  have hw:=Vu.DefectActualStarInsertedModel.actual_block G t E hd η hη a C r l R hr hR hg ha hf hz hr1 hδ h1 small hL sm
  have hpos:0<((η:ℂ)*Complex.I).im:=by simpa [Complex.mul_im] using hη
  have hH:(M₀).IsHermitian:=(Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G).submatrix _
  have hsmall:‖h₀‖+cₙ*κ≤7/8:=by linarith [Vu.DefectActualInsertedEdgeMass.cavity_three_quarters d η hd hη]
  have hmat:∀a b,‖green H₀ z₀ (newF a) (newF b)-(h₀ • (1:Matrix (idx n) (idx n) ℂ)) a b‖≤κ:=by
    intro a b;by_cases e:a=b <;> simpa [Matrix.one_apply,e] using hw.1 a b
  have hx:=Vu.DefectActualReinsertionWard.actual_bound H₀ (hH.sub (Vu.DefectActualReinsertionWard.hermitian F)) z₀ hpos newF
    (F (i,true)) (F (k,true)) h₀ κ κ hκ hsmall hmat (hw.2 i)
  have hs:A=H₀+edges newF:=switched G t E r hf
  rw [hs]
  simpa only [idx,Vu.DefectActualPairedEntryCap.I,Fintype.sum_prod_type,Fintype.sum_bool,matching,
    Bool.false_eq_true,if_false,if_true,Finset.sum_add_distrib] using hx
#print axioms physical
end Vu.DefectActualStarInsertedCorrection
