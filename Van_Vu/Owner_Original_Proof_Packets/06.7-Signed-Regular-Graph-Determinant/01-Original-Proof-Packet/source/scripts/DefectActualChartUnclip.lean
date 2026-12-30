import scripts.DefectActualWeightedChartTransfer
/-! A single physical guard bounds every offdiagonal of the deleted
four-terminal matrix, including the two old-partner entries. Therefore the
clipped observable introduced before choosing a chart agrees with the
true untruncated product on the chosen chart; no inverse-tail event. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualThreeCompletions
 Vu.DefectActualManyEdgeCompletion Vu.DefectActualWeightedChartTransfer Vu.DefectActualClippedChartGuards
 Vu.DefectCrossProductStability
namespace Vu.DefectActualChartUnclip
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def slot:Fin 4→I 2:=![(0,false),(0,true),(1,false),(1,true)]
theorem slot_inj:Function.Injective slot:=by decide
theorem site_slot (s:Proposal N d) (i:Fin 4):v₂ s (slot i)=site s i:=by fin_cases i <;> rfl
theorem physical (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (i j:Fin 4) (hij:i≠j):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η))
  E≤1/16 → guard (admiss R r P) s →
  ‖deletedGreen η (deleted s) (site s i) (site s j)‖≤32*E:=by
  intro P E hE hh
  let G:=graphOf s;let f:=v₂ s;let ε:=error a C d N l (param d η)
  have hg:=hh.2.1.1;have hp:=hh.2.1.2.2
  have trees(k:I 2):(graphBall (graphOf s).val (v₂ s k) (r+1)).IsTree:=by
    apply tree_move _ _ _ _ (step s k)
    change (graphBall (graphOf s).val (if k.1=0 then Vu.DefectActualRegularSwitchLaw.a s else c s) (r+2)).IsTree
    rcases k with ⟨u,k⟩;fin_cases u
    · exact hp.1
    · exact hp.2.1
  have hcard:(Fintype.card (I 2):ℝ)=4:=by norm_num [I]
  have small:(Fintype.card (I 2):ℝ)*(2*E)≤1/2:=by rw [hcard];linarith only [hE]
  have hD:=Vu.DefectActualLiteralSourceCaps.literal_deletion G hd η hη a C f r l R hr hR hg trees (mates s) (different s r hp) hh.2.1.2.1 small (slot i) (slot j)
  have hdg:G.val.adjMatrix ℂ-edges f=(deleted s).adjMatrix ℂ:=by
    rw [Vu.DefectActualFourTerminalFactor.deleted_adj s hh.1]
    exact congrArg (fun M=>(graphOf s).val.adjMatrix ℂ-M) (bond_two s)
  have hs:slot i≠slot j:=fun e=>hij (slot_inj e)
  rw [hdg,if_neg hs,sub_zero,hcard] at hD
  change ‖deletedGreen η (deleted s) (v₂ s (slot i)) (v₂ s (slot j))‖≤8*4*E at hD
  simpa only [site_slot,show (8:ℝ)*4=32 by norm_num] using hD
theorem actual (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (b:Bool) (i j k t:Fin 4) (hij:i≠j) (hkt:k≠t):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η))
  0≤E → E≤1/16 → guard (admiss R r P) s →
  clipTest η (258*E) b i j k t (deleted s) (site s)=
    deletedGreen η (deleted s) (site s i) (site s j)*op b (deletedGreen η (deleted s) (site s k) (site s t)):=by
  intro P E hE h1 hh
  have hc:32*E≤258*E:=by linarith only [hE]
  unfold clipTest
  rw [clip_eq _ _ ((physical s hd η a C hη r l R hr hR i j hij h1 hh).trans hc),
      clip_eq _ _ ((physical s hd η a C hη r l R hr hR k t hkt h1 hh).trans hc)]
#print axioms physical
#print axioms actual
end Vu.DefectActualChartUnclip
