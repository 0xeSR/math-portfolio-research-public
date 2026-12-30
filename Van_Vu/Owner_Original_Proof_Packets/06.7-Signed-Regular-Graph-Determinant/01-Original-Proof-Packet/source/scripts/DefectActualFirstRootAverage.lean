import scripts.DefectActualScalarStarMean
/-! Integrate the physically switched cross-entry discrepancy over *all*
old root orders and all remote edges. A root order that never realizes
the good event contributes exactly zero; every active root set has
cardinality exactly j, so no graph-dependent coefficient remains. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualAssembledChart Vu.DefectActualCoordinateWardLift Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualStarSurgery Vu.DefectActualChartNeighborMinor Vu.DefectActualCommonStarGeometry
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
  Vu.DefectActualSourceRescaling Vu.DefectActualConditionalStarDifference
  Vu.DefectActualPairedEntryCap Vu.DefectActualScalarStarMean
namespace Vu.DefectActualFirstRootAverage
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def loss_j (j:ℕ) (m:ℂ) (δ:ℝ):ℝ:=Vu.DefectActualRootSchurComparison.loss (Fin j) m δ
def kappa (n:ℕ) (L:ℝ):ℝ:=Vu.DefectActualInsertionBlock.cap n L (8*(Fintype.card (I n):ℝ)*L)
theorem loss_eq {S:Type*} [Fintype S] (hs:Fintype.card S=j) (m:ℂ) (δ:ℝ):
    Vu.DefectActualRootSchurComparison.loss S m δ=loss_j j m δ:=by
  simp only [loss_j,Vu.DefectActualRootSchurComparison.loss,Vu.DefectActualRootSchurComparison.cap,
    Vu.DefectActualRootSchurLipschitz.budget,hs,Fintype.card_fin]
theorem budget_nonneg (N n j:ℕ) (m h:ℂ) (δ η L κ B U:ℝ) (hδ:0≤δ) (hη:0≤η) (hL:0≤L) (hB:0≤B) (hU:0≤U):
    0≤Vu.DefectActualScalarStarMean.budget N n j m h δ η L κ B U:=by
  have hc:=Vu.DefectActualFixedRemoteJet.coeff_nonneg n
  unfold Vu.DefectActualScalarStarMean.budget rho mateErr
  positivity
theorem budget_affine (N n j:ℕ) (m h:ℂ) (δ η L κ B U:ℝ):
    Vu.DefectActualScalarStarMean.budget N n j m h δ η L κ B U=
    Vu.DefectActualScalarStarMean.budget N n j m h δ η L κ B 0+
      (512*(Fintype.card (I n):ℝ)*κ^2)*U:=by unfold Vu.DefectActualScalarStarMean.budget;ring
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ)
  (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "ε₀" => error a C d N l (param d η)
local notation "δ" => err d r η ε₀
local notation "L₀" => loss_j j m₀ δ
local notation "cₙ" => (Fintype.card (I n):ℝ)
local notation "κ" => kappa n L₀
local notation "B₀" => ((ε₀+finiteReferenceConstant d)/factor d)
def fullScore (i k:Fin n) (t:Coordinates G j):ℝ:=
  let a:=split G E t
  Vu.DefectActualConditionalStarDifference.score G E a.1 η r i k a.2
set_option maxHeartbeats 900000 in
include hr hR hg hz hη in
theorem actual (hN:0<N) (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (hL:0≤L₀) (sm:8*cₙ*L₀≤1) (hκ:0≤κ) (tiny:cₙ*κ≤1/8) (heps:max δ L₀≤1/16)
    (hB:0≤B₀) (i k:Fin n) (hik:i≠k):
    (𝔼 t:Coordinates G j,fullScore G E η r i k t)≤
       Vu.DefectActualScalarStarMean.budget N n j m₀ h₀ δ η L₀ κ B₀ (edgeTerm G η m₀ h₀):=by
  let R₀:=Vu.DefectActualScalarStarMean.budget N n j m₀ h₀ δ η L₀ κ B₀ (edgeTerm G η m₀ h₀)
  let P:=fun (o:RootOrder G j) (e:sample G n)=>Vu.DefectActualConditionalStarDifference.score G E o η r i k e
  have hU:0≤edgeTerm G η m₀ h₀:=Finset.expect_nonneg (fun u _=>by split <;> positivity)
  have hpos:0≤R₀:=budget_nonneg _ _ _ _ _ _ _ _ _ _ _ hδ hη.le hL hB hU
  have per(o:RootOrder G j):(𝔼 e:sample G n,P o e)≤R₀:=by
    by_cases active:∃e:sample G n,event G E o r e
    · obtain ⟨w,hw⟩:=active
      have hc:Fintype.card (rootSet o)=j:=root_card G (chart G E o w) r hw.2
      have heq:=loss_eq hc m₀ δ
      have hm:=Vu.DefectActualScalarStarMean.actual G E o hd η hη a C r l R hr hR hg hz hN w hw hr1 hδ h1 small
      rw [heq] at hm
      exact hm hL sm hκ tiny heps i k hik
    · have z(e:sample G n):P o e=0:=by
        have he:¬event G E o r e:=fun h=>active ⟨e,h⟩
        simp only [P,Vu.DefectActualConditionalStarDifference.score,dif_neg he]
      simpa only [z,Finset.expect_const_zero] using hpos
  let v:Fin N:=⟨0,hN⟩
  haveI:Nonempty (RootOrder G j):=⟨⟨fun _=>v,fun _=>Fintype.equivOfCardEq (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,G.property.degree_eq])⟩⟩
  have w:=Finset.expect_le_expect (s:=Finset.univ) (fun o _=>per o)
  rw [Fintype.expect_const] at w
  change (𝔼 t:Coordinates G j,P ((split G E t).1) ((split G E t).2))≤_
  rw [actual_law G E P];exact w
#print axioms budget_affine
#print axioms actual
end Vu.DefectActualFirstRootAverage
