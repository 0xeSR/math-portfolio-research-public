import scripts.DefectActualClippedChartGuards
import scripts.DefectActualCompactPhaseResponse
import scripts.DefectActualCompactPhysicalSecond
import scripts.DefectActualMesoscopicGraphStationarity
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicRejection
open Vu.DefectActualBicyclicFlux Vu.DefectActualCompactPhysicalEnergy Vu.DefectActualCompactPhysicalBias
open Vu.DefectActualClippedChartGuards Vu.DefectActualMesoscopicRemovableTest
namespace Vu.DefectActualCompactMeasureComparison
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def φ(G:Graph N d)(η t:ℝ):ℂ:=Vu.DefectReversiblePhaseStationarity.phase t (Vu.DefectActualSwitchTransportODE.centeredX η G)
def V(G:Graph N d)(η:ℝ):ℂ:=𝔼 s:Pair G,g (Dtrue G η s)
def cost(R:ℕ)(η:ℝ):ℝ:=𝔼 G:Graph N d,if good R G then energyAt G η else 0
theorem left [Nonempty (Graph N d)](R:ℕ)(η t:ℝ):
 (𝔼 s:Proposal N d,if good R (graphOf s) then Vu.DefectActualCompactPhaseResponse.F s η t*g (Vu.DefectActualCompactPhaseResponse.D s η) else 0)=
 masked (good R) (fun G:Graph N d=>φ G η t*V G η):=by
 rw [Vu.DefectActualMesoscopicGraphStationarity.avg_pair]
 unfold masked;apply Finset.expect_congr rfl;intro G _
 by_cases hg:good R G
 · rw [if_pos hg]
   change (𝔼 s:Pair G,if good R G then φ G η t*g (Dtrue G η s) else 0)=φ G η t*(𝔼 s:Pair G,g (Dtrue G η s))
   simp only [if_pos hg,Finset.mul_expect]
 · rw [if_neg hg];change (𝔼 s:Pair G,if good R G then _ else (0:ℂ))=0;simp only [if_neg hg,Finset.expect_const_zero]
theorem right(R:ℕ)(η h:ℝ)(hd:3≤d)(hh:0<h)(hη:h≤η):
 (𝔼 s:Proposal N d,if good R (graphOf s) then ‖Vu.DefectActualCompactPhaseResponse.D s η-1‖^2 else 0)≤
 12*(M h)^2*cost (N:=N) (d:=d) R η:=by
 rw [Vu.DefectActualOrdinaryBoundaryFlux.proposal_real];unfold cost;rw [Finset.mul_expect];apply Finset.expect_le_expect;intro G _
 by_cases hg:good R G
 · simp only [if_pos hg]
   have h:=Vu.DefectActualCompactPhysicalSecond.actual G η h hd hh hη
   rw [Vu.DefectActualCompactPhysicalEnergy.rprod] at h
   change (𝔼 a:OrientedEdge G,𝔼 b:OrientedEdge G,if good R G then ‖Dtrue G η (a,b)-1‖^2 else 0)≤_
   simpa only [if_pos hg] using h
 · change (𝔼 a:OrientedEdge G,𝔼 b:OrientedEdge G,if good R G then _ else 0)≤12*(M h)^2*(if good R G then _ else 0)
   simp [hg]
theorem stationary [Nonempty (Graph N d)](R:ℕ)(η h t:ℝ)(hd:3≤d)(hh:0<h)(hη:h≤η):
 ‖masked (good R) (fun G:Graph N d=>φ G η t*V G η)‖≤48*|t| * (M h)^2*cost (N:=N) (d:=d) R η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=by
 have hs:=Vu.DefectActualCompactPhaseResponse.actual (N:=N) (d:=d) R η t (hh.trans_le hη)
 rw [left] at hs
 have hR:=mul_le_mul_of_nonneg_left (right (N:=N) (d:=d) R η h hd hh hη) (by positivity : 0≤8*|t|)
 linarith only [hs,hR]
#print axioms left
#print axioms right
#print axioms stationary
end Vu.DefectActualCompactMeasureComparison
