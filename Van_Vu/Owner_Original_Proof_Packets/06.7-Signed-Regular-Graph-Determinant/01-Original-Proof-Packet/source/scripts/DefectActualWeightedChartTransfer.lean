import scripts.DefectActualClippedChartGuards
import scripts.DefectActualChartPositions
import scripts.DefectActualCrossProductBudget
/-! One actual chart transports an arbitrary bounded deleted observable,
retaining the mark-dependent energy on the true event in the phase
change error. There is no assumed simultaneous acceptance. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison Vu.DefectActualThreeCompletions
 Vu.DefectActualOrdinaryRejection Vu.DefectActualClippedChartGuards Vu.DefectActualChartPositions
 Vu.DefectActualLocalStarScale Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualLiteralSourceCaps Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE
 Vu.DefectCrossProductStability
namespace Vu.DefectActualWeightedChartTransfer
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev Obs (N:ℕ):=SimpleGraph (Fin N)→(Fin 4→Fin N)→ℂ
def orig (f:Obs N) (s:Proposal N d):ℂ:=f (deleted s) (site s)
def mid (f:Obs N) (b:Bool) (s:Proposal N d):ℂ:=f (deleted s) (fun i=>site s (idx b i))
def dest (f:Obs N) (b:Bool) (s:Proposal N d):ℂ:=f (deleted s) (fun i=>site s (reverseBit b (idx b i)))
def loss (b:Bool) (q:Proposal N d→Prop) (f:Obs N):ℝ:=
  𝔼 s:Proposal N d,if active b q s then ‖mid f b s‖ else 0
theorem actual (b:Bool) (R:ℕ) (γ η M L:ℝ) (hN:0<N) (hd:0<d) (P:Graph N d→Prop)
    (F:Graph N d→ℂ) (f:Obs N) (hm:0≤M)
    (hc:∀s:Proposal N d,Ω R P (graphOf s)→‖F (graphOf s)*orig f s‖≤M):
  let q:=admiss R (radius d γ η) P
  (∀s:Proposal N d,active b q s→‖F (graphOf (τ b s))-F (graphOf s)‖≤L) →
  ‖masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*orig f s)-
    masked (guard q) (fun s=>F (graphOf s)*dest f b s)‖≤M*β₀ R γ η P+L*loss b q f:=by
  intro q hL
  have h₀:=Vu.DefectActualClippedChartGuards.actual b R γ η M hN hd P (fun s=>F (graphOf s)*orig f s) hm hc
  have h₁:=Vu.DefectActualThreeCompletions.weighted b q (fun s=>F (graphOf s)) f
  have h₂:=Vu.DefectActualChartPhaseTransport.weighted (Proposal N d) (active b q) (fun s=>F (graphOf (τ b s))) (fun s=>F (graphOf s)) (mid f b) L hL
  have h₃:=Vu.DefectActualChartPositions.actual b q F f
  let x:=masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*orig f s)
  let y:=masked (active b q) (fun s=>F (graphOf s)*orig f s)
  let z:=masked (guard q) (fun s=>F (graphOf s)*dest f b s)
  have hA:‖x-y‖≤M*β₀ R γ η P:=h₀
  have hB:‖y-z‖≤L*loss b q f:=by
    change ‖(𝔼 s:Proposal N d,if active b q s then F (graphOf s)*f (deleted s) (site s) else 0)-
        (𝔼 s:Proposal N d,if guard q s then F (graphOf s)*f (deleted s) (fun i=>site s (reverseBit b (idx b i))) else 0)‖≤_
    rw [h₁,←h₃];exact h₂
  have hh:=dist_triangle x y z;rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hh
  exact hh.trans (add_le_add hA hB)
def clipTest (η T:ℝ) (sb:Bool) (i j k l:Fin 4):Obs N:=
  fun D v=>clip T (deletedGreen η D (v i) (v j))*op sb (clip T (deletedGreen η D (v k) (v l)))
theorem test_cap (η T:ℝ) (sb:Bool) (i j k l:Fin 4) (hT:0≤T) (D:SimpleGraph (Fin N)) (v:Fin 4→Fin N):
    ‖clipTest η T sb i j k l D v‖≤T^2:=by
  unfold clipTest;rw [norm_mul,op_norm,pow_two]
  exact mul_le_mul (clip_cap T hT _) (clip_cap T hT _) (norm_nonneg _) hT
theorem characteristic (b sb:Bool) (R l:ℕ) (γ η a C c:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (i j k t:Fin 4):
  let r:=radius d γ η;let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P;let f:=clipTest η (258*E) sb i j k t (N:=N)
  let F:=fun G:Graph N d=>phase c (centeredX η G)
  r≤l → 4*l+1≤R → 0≤E → E≤1 →
  ‖masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*orig f s)-masked (guard q) (fun s=>F (graphOf s)*dest f b s)‖≤
    (258*E)^2*β₀ R γ η P+(|c| *(168*E))*loss b q f:=by
  intro r P E q f F hr hR hE h1
  apply actual b R γ η _ _ hN (by omega) P F f (sq_nonneg _)
  · intro s _
    rw [norm_mul,show ‖F (graphOf s)‖=1 from phase_norm ..,one_mul]
    exact test_cap η _ sb i j k t (by positivity) _ _
  · intro s hs
    exact Vu.DefectActualChartPhaseTransport.point s b hd η a C c hη r l R hr hR hE h1 hs
#print axioms actual
#print axioms characteristic
end Vu.DefectActualWeightedChartTransfer
