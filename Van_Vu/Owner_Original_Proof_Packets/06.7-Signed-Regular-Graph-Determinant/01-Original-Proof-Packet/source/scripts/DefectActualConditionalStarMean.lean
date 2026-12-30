import scripts.DefectActualConditionalStarDifference
/-! Actual annealed discrepancy of the true toggled-graph resolvent at
two distinct remote marks, conditional only on the *old* graph and fixed
old root order. The only non-Ward term is the physical own-mate score
for one sampled edge; it is not an undeclared remainder or unknown drift. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData
  Vu.DefectActualChartNeighborMinor Vu.DefectActualRemoteRemainderMoment Vu.DefectActualCoordinateWardLift
  Vu.DefectActualRemoteProfileMoment Vu.DefectActualAssembledChart Vu.DefectActualStarWitness
  Vu.DefectActualSourceRescaling Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
  Vu.DefectActualConditionalStarDifference Vu.DefectActualFixedRemoteJet Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualPairedEntryCap Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualConditionalStarMean
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (o:RootOrder G j) (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ)
  (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "δ" => err d r η (error a C d N l (param d η))
local notation "η₁" => Vu.DefectActualRootSchurComparison.loss (rootSet o) m₀ δ
local notation "cₙ" => (Fintype.card (I n):ℝ)
local notation "κ" => Vu.DefectActualInsertionBlock.cap n η₁ (8*cₙ*η₁)
local notation "E₀" => event G E o r
local notation "W₀" => scale G (rootSet o) η m₀ δ
set_option maxHeartbeats 800000 in
include hr hR hg hz hη in
theorem actual (hN:0<N) (w:sample G n) (hw:E₀ w) (ho:usableNeighbors G E o)
    (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (hL:0≤η₁) (sm:8*cₙ*η₁≤1) (hκ:0≤κ) (tiny:cₙ*κ≤1/8) (i k:Fin n) (hik:i≠k):
    (𝔼 e:sample G n,Vu.DefectActualConditionalStarDifference.score G E o η r i k e)≤
        2*(2*(coeff n*cₙ^2*η₁^2*W₀)+32*Vu.DefectActualTwoEdgeUnpuncture.loss (rootSet o) m₀ δ η)+
        (128*cₙ*κ^2)*((∑p:Fin n,9*cₙ^2*((green (principal G (rootSet o)) z₀ (y G E o ho p) (y G E o ho p)).im/η/(N:ℝ)))+
          (2*(𝔼 u:OrientedEdge G,Vu.DefectActualPuncturedOwnLaw.cutScore G (rootSet o) η
               (Vu.DefectActualRemoteCutMean.projection G (rootSet o) E₀ k) u)+(n:ℝ)*162*cₙ^12*W₀)):=by
  let T:=rootSet o
  let B:=event G E o r
  have hd':0<d:=by omega
  have hroot(u v:T):‖green (G.val.adjMatrix ℂ) z₀ u.val v.val-(if u=v then m₀ else 0)‖≤δ:=by
    have h:=root_block G (chart G E o w) hd η hη a C r l R hr hR hg hw.1 hw.2 hz u v
    by_cases eq:u=v <;> simpa [Matrix.one_apply,eq] using h
  have hrootSize:(Fintype.card T:ℝ)*(‖m₀⁻¹‖*δ)≤1/2:=by
    have hs:Fintype.card T=j:=root_card G (chart G E o w) r hw.2
    rwa [hs]
  have hsource(e:sample G n)(_hk:kept G T e)(he:B e)(a' b':I n):‖masked G T η e a' b'-K₀ m₀ (g d η) a' b'‖≤η₁:=by
    rw [masked_eq G E o e η a' b']
    exact Vu.DefectActualChartRemoteMinor.physical G (chart G E o e) E hd η hη a C r l R hr hR hg he.1 he.2 hz hδ h1 small a' b'
  have hm:m₀≠0:=by intro he;exact g_ne_zero d η hd hη (by simpa only [he,zero_mul,add_zero,mul_one] using center_law d η hd hη)
  have hM:=Vu.DefectActualPhysicalCrossMean.actual G hd' hN T η hη m₀ m₀ (Vu.DefectUniformGraphEndpoint.cavityU d η) δ η₁ hm hδ
    hroot hrootSize (cavity_norm d η hd hη) (center_law d η hd hη) hL sm B i k hik true true hsource
  have hW:=Vu.DefectActualRightColumn.actual G hd' hN T η hη m₀ m₀ (g d η) δ η₁ hm hδ hroot hrootSize
    (cavity_norm d η hd hη) (center_law d η hd hη) hL sm (y G E o ho) B k hsource
  have h:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>pointwise G E o hd η hη a C r l R hr hR hg hz ho hr1 hδ h1 small hL sm hκ tiny i k e)
  rw [Finset.expect_add_distrib,←Finset.mul_expect,←Finset.mul_expect] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hM (by norm_num)) (mul_le_mul_of_nonneg_left hW (by positivity)))
#print axioms actual
end Vu.DefectActualConditionalStarMean
