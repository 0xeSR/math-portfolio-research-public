import scripts.DefectActualAllCovarianceCharts
import scripts.DefectActualIidProxyLedger
/-! A single finite theorem on literal deleted-graph coordinates:
only conjugated identical unordered supports carry the Ward singularity.
All ten support combinations needed for the determinant and half drift
come with explicit nonsingular, chart and rejected-mark errors. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualCrossProductBudget Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualChartPositions Vu.DefectActualChosenCovariance
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectUniformGraphEndpoint
 Vu.DefectActualDeletedPairComparison Vu.DefectActualWeightedCross Vu.DefectActualAllCovarianceCharts
namespace Vu.DefectActualPhysicalCovarianceReduction
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def signalTerm (sb:Bool) (i j k t:Fin 4) (G:Graph N d) (η:ℝ):ℂ:=
    if (sb=true ∧ ((i=k ∧ j=t)∨(i=t ∧ j=k))) then (1+((cavityU d η:ℝ):ℂ)^2)^2*((((signal G η).im/η):ℝ):ℂ) else 0
theorem signal_norm (G:Graph N d) (η B:ℝ) (hN:0<N) (hd:0<d) (hb:∀v:Fin N,‖resolvent G η v v‖≤B):‖signal G η‖≤B:=by
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  rw [←show (𝔼 e:OrientedEdge G,Vu.DefectActualConditionalSwitchDrift.u G η e)=signal G η from (Vu.DefectActualConditionalSwitchDrift.diag_means G η hd).1]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans;rw [←Fintype.expect_const (ι:=OrientedEdge G) B]
  apply Finset.expect_le_expect;intro e _;exact hb _
set_option maxHeartbeats 1400000 in
theorem actual (η a C γ c B:ℝ) (R l:ℕ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1) (hB:0≤B) (hG:Nonempty (Graph N d))
   (sb:Bool) (i j k t:Fin 4) (hij:i≠j) (hkt:k≠t):
  let r:=radius d γ η;let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P;let F:=fun G:Graph N d=>phase c (centeredX η G)
  r≤l→4*l+1≤R→0≤E→E≤1/32→(error a C d N l (param d η)+finiteReferenceConstant d)/factor d≤B →
  ‖(N:ℂ)*masked (guard q) (fun s=>F (graphOf s)*physical η sb i j k t s)-
      (𝔼 G:Graph N d,if Ω R P G then F G*signalTerm sb i j k t G η else 0)‖≤
    (N:ℝ)*((2*(258*E)^2+(4*B)^2)*β₀ R γ η P+(K*E+|c| *(168*E)*(K*E+4))*(8*(B/((N:ℝ)*η))))+
      48*(1+B+Vu.DefectActualQuadraticTraceIntegral.stat N d R η):=by
  intro r P E q F hr hR hE hs hB₀;letI:=hG
  let p:=fun s:Proposal N d=>Ω R P (graphOf s)
  obtain ⟨m,hl,hw⟩:=Vu.DefectActualAllCovarianceCharts.all η a C γ c B R l hN hd hη hB hG sb i j k t hij hkt hr hR hE hs hB₀
  let z:=idx3 m;let x:=leftBit (z i) (z j);let y:=rightBit (z i) (z j);let u:=leftBit (z k) (z t);let v:=rightBit (z k) (z t)
  have H(G:Graph N d):Vu.DefectActualIidProxyLedger.target G η sb x y u v=signalTerm sb i j k t G η:=by
    have h:(x=u ∧ y=v)↔((i=k ∧ j=t)∨(i=t ∧ j=k)):=hl
    cases sb <;> simp [Vu.DefectActualIidProxyLedger.target,Vu.DefectActualRawCovarianceLedger.lead,signalTerm,h]
  have hcap(G:Graph N d)(hg:Ω R P G):‖signal G η‖≤B:=signal_norm G η B hN (by omega) (fun v=>(literal_global G hd η hη a C l R hR hg.1 hg.2 v v).trans hB₀)
  have hu:=Vu.DefectActualIidProxyLedger.actual R P F η B hN hd hη h1 hB (fun G=>(phase_norm ..).le) hcap sb x y u v
  simp_rw [H] at hu
  let A:=masked (guard q) (fun s=>F (graphOf s)*physical η sb i j k t s)
  let B':=masked p (fun s=>F (graphOf s)*proxy η sb (z i) (z j) (z k) (z t) s)
  let D:=𝔼 G:Graph N d,if Ω R P G then F G*signalTerm sb i j k t G η else 0
  have htr:=dist_triangle ((N:ℂ)*A) ((N:ℂ)*B') D;simp only [dist_eq_norm,←mul_sub,norm_mul,Complex.norm_natCast] at htr
  exact htr.trans (add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg N)) hu)
#print axioms signal_norm
#print axioms actual
end Vu.DefectActualPhysicalCovarianceReduction
