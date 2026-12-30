import scripts.DefectActualNormalizedTransportMoments
import scripts.DefectActualCubicTransportEnvelope
import scripts.DefectActualProjectedTraceDrift
/-! Exact normalized errors for the original characteristic ODE, including
the absolute third moment and the unavoidable factor one quarter in drift.
This keeps the actual graph and the good fraction throughout. -/
noncomputable section
open LocalLaw Vu.DefectActualPotentialDeriv
open scoped BigOperators Classical
open Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection Vu.DefectActualLocalStarScale
 Vu.DefectActualRegularSwitchLaw Vu.DefectActualWardPoleToTransport Vu.DefectActualBicyclicFlux
 Vu.DefectActualTransportVarianceSplice Vu.DefectActualConditionedPhysicalMoment
 Vu.DefectActualNormalizedTransportMoments Vu.DefectActualNativeMomentWindow
 Vu.DefectActualSwitchTransportODE Vu.DefectGeometryConditionedBand Vu.DefectReversiblePhaseStationarity
 Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger Vu.DefectActualProjectedTraceDrift
namespace Vu.DefectActualConditionedErrorIdentities
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def source (N d R:ℕ)(η u:ℝ):ℂ:=(N:ℂ)*masked (good R) (fun G:Graph N d=>F η (phaseScale N u) G*deriv η G)
theorem derivative (R:ℕ)(η u:ℝ):source N d R η u=(N:ℂ)*fraction (good (N:=N) (d:=d) R)*(driftK N d η*traceDrift (good (N:=N) (d:=d) R) u η):=by
 let p:Graph N d→Prop:=good R
 have h(g:Graph N d):F η (phaseScale N u) g*deriv η g=driftK N d η*((centeredLogDerivative N d η g:ℂ)*Vu.DefectLevyBridge.phase u (heightNormalized N d η g)):=by
   unfold F Vu.DefectActualProjectedTraceDrift.deriv;rw [phase_weight_exact];unfold driftK;push_cast;ring
 unfold source;rw [normalized];simp_rw [h];unfold traceDrift goodExpect;rw [←Finset.mul_expect];ring
theorem pole_id (R:ℕ)(η u:ℝ)(hn:0<N)(hη:0<η):
 8*pole N d R η (phaseScale N u)=(N:ℂ)*fraction (good (N:=N) (d:=d) R)*(varianceB N d η*conditionedChar N d (good R) u η):=by
 unfold pole;rw [characteristic];unfold varianceB
 have hn':(N:ℂ)≠0:=by exact_mod_cast hn.ne'
 have hη':(η:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hη.ne'
 field_simp [hn',hη'];ring
theorem actual (R r:ℕ)(P:Graph N d→Prop)(η u:ℝ)(hn:0<N)(hd:0<d)(hη:0<η):
 let p:Graph N d→Prop:=good R;let q:=admiss R r P;let c:=phaseScale N u;let t:=phaseT N u;let o:=pole N d R η c
 let m:=avg q η c (fun s=>(Vu.DefectActualTransportVarianceSplice.a η q s:ℂ))
 let v:=avg q η c (fun s=>(Vu.DefectActualTransportVarianceSplice.a η q s:ℂ)^2)
 ((N:ℂ)*fraction p*varianceError p q u η=(N:ℂ)*v-8*o) ∧
 ((N:ℂ)*fraction p*driftError p q u η=(N:ℂ)*m-(source N d R η u-2*t*o)):=by
 intro p q c t o m v
 obtain ⟨hm,hv⟩:=conditioned R r P η u hn hd hη
 change m=fraction p*switchDrift p q u η at hm;change v=fraction p*switchVariance p q u η at hv
 have hp:=pole_id (d:=d) R η u hn hη
 change 8*o=(N:ℂ)*fraction p*(varianceB N d η*conditionedChar N d p u η) at hp
 have ht:=derivative (N:=N) (d:=d) R η u
 change source N d R η u=(N:ℂ)*fraction p*(driftK N d η*traceDrift p u η) at ht
 constructor
 · rw [hv,hp];unfold varianceError;ring
 · rw [hm,ht];unfold driftError;change _ = _-(_-2*phaseT N u*o)
   linear_combination -(phaseT N u/4)*hp
theorem cubic (R:ℕ)(β γ η:ℝ)(hd:3≤d)(hn:0<N)(hη:0<η):
 let p:Graph N d→Prop:=good R;let q:=admiss R (radius d γ η) (spec N d β η hd)
 (Vu.DefectActualCubicMomentWindow.avg true N d R β γ η hd:ℂ)=fraction p*((𝔼 s:GoodProposal p,|increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s|^3:ℝ):ℂ):=by
 intro p q
 have hh:=master R (radius d γ η) (spec N d β η hd) η hn (show 0<d by omega) hη (fun _=>1) (fun x:ℝ=>((|x|^3:ℝ):ℂ)) (by simp)
 simp only [one_mul,←Complex.ofReal_expect] at hh
 refine Eq.trans ?_ hh;unfold Vu.DefectActualCubicMomentWindow.avg masked
 rw [Complex.ofReal_expect];apply Finset.expect_congr rfl;intro s _
 change ((if Vu.DefectActualDeletedPairComparison.guard q s then Vu.DefectActualCubicMomentWindow.test true η q s else 0:ℝ):ℂ)=(if Vu.DefectActualDeletedPairComparison.guard q s then _ else 0)
 split <;> rfl
#print axioms derivative
#print axioms pole_id
#print axioms actual
#print axioms cubic
end Vu.DefectActualConditionedErrorIdentities
