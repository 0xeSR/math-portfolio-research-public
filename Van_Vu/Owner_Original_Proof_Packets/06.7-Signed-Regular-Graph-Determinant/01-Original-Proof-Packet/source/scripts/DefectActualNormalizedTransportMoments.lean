import scripts.DefectActualConditionedPhysicalMoment
import scripts.DefectActualTransportVarianceSplice
/-! Exact passing of the literal guarded log moment and its covariance to
the good-geometry-conditioned reversible law in the characteristic ODE.
No density of the determinant, moment bound or stochastic assumption. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualDeletedPairComparison Vu.DefectActualConditionedPhysicalMoment
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualAlternatePhaseBridge Vu.DefectActualTransportVarianceSplice Vu.DefectActualWardPoleToTransport
 Vu.DefectGeometryConditionedBand Vu.DefectActualBicyclicFlux Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualNormalizedTransportMoments
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem increment_on_guard (q:Proposal N d→Prop) (η:ℝ) (hη:0<η) (s:Proposal N d) (hs:guard q s):
 Δ η s=a η q s:=by
 have h:(switchEquiv N d q) s=rawFlip s:=by change restrictedFlip rawFlip q s=rawFlip s;exact if_pos hs.2
 unfold Δ centeredX Vu.DefectActualTransportVarianceSplice.a;rw [sub_sub_sub_cancel_right,←h];exact graphRatio_log_increment _ _ η hη s
theorem master (R r:ℕ)(P:Graph N d→Prop)(η:ℝ)(hN:0<N)(hd:0<d)(hη:0<η)(F:Proposal N d→ℂ)(f:ℝ→ℂ)(hf:f 0=0):
 let p:=good R;let q:=admiss R r P
 masked (guard q) (fun s=>F s*f (a η q s))=fraction p*(𝔼 s:GoodProposal p,F s.val*f (increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s)):=by
 intro p q
 refine Eq.trans ?_ (Vu.DefectActualConditionedPhysicalMoment.actual p q (fun _ h=>h.1) hN hd F (fun s=>centeredX η (graphOf s)) f hf)
 unfold masked;apply Finset.expect_congr rfl;intro s _
 by_cases h:guard q s
 · simp only [if_pos h];change F s*f (a η q s)=F s*f (Δ η s);rw [increment_on_guard q η hη s h]
 · simp [h]
theorem conditioned (R r:ℕ)(P:Graph N d→Prop)(η u:ℝ)(hN:0<N)(hd:0<d)(hη:0<η):
 let p:=good R;let q:=admiss R r P;let c:=phaseScale N u
 (avg q η c (fun s=>(a η q s:ℂ))=fraction p*switchDrift p q u η) ∧
 (avg q η c (fun s=>(a η q s:ℂ)^2)=fraction p*switchVariance p q u η):=by
 intro p q c
 let F':=fun s:Proposal N d=>F η c (graphOf s)
 constructor
 · exact master R r P η hN hd hη F' (fun x=>(x:ℂ)) (by simp)
 · exact master R r P η hN hd hη F' (fun x=>(x:ℂ)^2) (by simp)
theorem characteristic (R:ℕ)(η u:ℝ):
 core (N:=N) (d:=d) R η (phaseScale N u)=fraction (good (N:=N) (d:=d) R)*conditionedChar N d (good R) u η:=by
 let p:Graph N d→Prop:=good R
 have he:(F (N:=N) (d:=d) η (phaseScale N u))=(fun g=>Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphTransportLedger.heightNormalized N d η g)):=funext (fun g=>phase_weight_exact g u η)
 exact (normalized p (F η (phaseScale N u))).trans (congrArg (fun f:Graph N d→ℂ=>fraction p*goodExpect p f) he)
#print axioms increment_on_guard
#print axioms master
#print axioms conditioned
#print axioms characteristic
end Vu.DefectActualNormalizedTransportMoments
