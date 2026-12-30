import scripts.DefectActualNativeAlternateTransport
import scripts.DefectActualFirstMomentTaylor
import scripts.DefectActualFullTraceDriftEnvelope
/-! Native first-moment equation in the original true graph and the
height-independent good mask. The real logarithm's holomorphic square
carries no pole; the sole old-phase correction is -2 i u pole. -/
noncomputable section
open LocalLaw Filter Set
open scoped Topology BigOperators Classical
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualNativeMomentWindow
 Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryRejection Vu.DefectUniformGraphEndpoint
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualNativeVarianceRate
 Vu.DefectActualTraceOriginalCutoff Vu.DefectActualOldPhaseTransport Vu.DefectActualWardPoleToTransport
 Vu.DefectActualRegularSwitchLaw Vu.DefectReversiblePhaseStationarity Vu.DefectActualCommonTransportCost
 Vu.DefectActualClippedChartGuards Vu.DefectActualBicyclicFlux Vu.DefectActualProjectedTraceDrift
open Vu.DefectActualNativeTraceWindow
namespace Vu.DefectActualFirstDriftTransport
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def main (N d R:ℕ)(η u:ℝ):ℂ:=(N:ℂ)*masked (good R) (fun G:Graph N d=>F η u G*deriv η G)
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
 ∃K:ℝ,0≤K ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→lo≤H→∀η∈Icc lo H,∀u:ℝ,|u|≤1→let q':=admiss R (radius d γ η) (spec N d β η hd)
 ‖(N:ℂ)*Vu.DefectActualFirstMomentTaylor.first q' η u-(main N d R η u-2*((u:ℂ)*Complex.I)*pole N d R η u)‖≤K*M N d R β γ η:=by
 obtain ⟨A,hA,hA'⟩:=Vu.DefectActualCubicTransportEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨B,hB,hB'⟩:=Vu.DefectActualNativeAlternateTransport.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨C,hC,hC'⟩:=Vu.DefectActualHoloCostEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨D,hD,hD'⟩:=Vu.DefectActualCovarianceTransportEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
 let s:=Vu.DefectActualFullTraceDriftEnvelope.C d;let t:=Vu.DefectActualFullTraceDriftEnvelope.K d
 obtain ⟨hB₀,hs,ht⟩:=Vu.DefectActualFullTraceDriftEnvelope.constants d hd
 let l:=48*(1+B₀ d);have hl:0≤l:=by unfold l;positivity
 let K:=A+s+t+2*B+(C+64*(D+l))/2
 refine ⟨K,by unfold K s t;positivity,?_⟩
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 filter_upwards [hA' 1 (by norm_num),hB',hC' 1 (by norm_num),hD' 1 (by norm_num),
  Vu.DefectActualFullTraceDriftEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ 1 (by norm_num),hn'.eventually (eventually_ge_atTop 2)] with z ha hb hc' hd' he hn
 intro N H lo R hG hband η hη u hu q'
 have hpos:0<η:=(Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)).trans_le hη.1
 let X:=Q N d β γ η;let Y:=J N d R η;let Z:=W N d R η;let T:=M N d R β γ η
 have hlog:0≤Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
 obtain ⟨hX,hY,hZ⟩:=positive N d R β γ η hd hpos hlog
 have hXT:X≤T:=by unfold T M X;linarith only [hY,hZ]
 have hYT:Y≤T:=by unfold T M Y;linarith only [hX,hZ]
 let o:=old q' η u;let p:=pole N d R η u;let v:ℂ:=(u:ℂ)*Complex.I
 have h₁:‖(N:ℂ)*Vu.DefectActualFirstMomentTaylor.J q' η u-main N d R η u‖≤s*X+t*Y:=by
   have hh:=((he hG hband).1 η hη (F η u) (fun G=>(phase_norm _ _).le))
   unfold main;rw [←mul_sub,norm_mul,Complex.norm_natCast];exact hh
 have h₂:‖(N:ℂ)*o-v*p‖≤B*T:=hb hG hband η hη u hu
 have h₃:(N:ℝ)*‖Vu.DefectActualFirstMomentTaylor.first q' η u-Vu.DefectActualFirstMomentTaylor.J q' η u+2*o+Vu.DefectActualProjectedHoloLog.obs q' η u/2‖≤A*X:=
   (mul_le_mul_of_nonneg_left (Vu.DefectActualFirstMomentTaylor.finite R η u β γ hd hpos) (Nat.cast_nonneg N)).trans ((ha hG hband).1 η hη false)
 have hel(v':ℝ)(hv:v'=u ∨ v'= -u)(i j k t':Fin 4)(hij:i≠j)(hkt:k≠t'):‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η v' hd false i j k t'‖≤D*X+l*Y:=by
   apply (hd' hG hband).1 η hη v' false i j k t' _ hij hkt;rcases hv with rfl|rfl <;> simpa using hu
 have h₄:(N:ℝ)*‖Vu.DefectActualProjectedHoloLog.obs q' η u‖≤C*X+64*(D*X+l*Y):=
   (Vu.DefectActualProjectedHoloLog.finite R η γ β u (D*X+l*Y) hd hel).trans (add_le_add_right ((hc' hG hband).1 η hη) _)
 apply (Vu.DefectActualFirstMomentTaylor.combine N _ _ o _ _ p v _ _ _ _ h₃ h₁ h₂ h₄).trans
 change A*X+(s*X+t*Y)+2*(B*T)+(C*X+64*(D*X+l*Y))/2≤K*T
 unfold K
 nlinarith only [mul_le_mul_of_nonneg_left hXT hA,mul_le_mul_of_nonneg_left hXT hs,mul_le_mul_of_nonneg_left hYT ht,
   mul_le_mul_of_nonneg_left hXT hC,mul_le_mul_of_nonneg_left hXT hD,mul_le_mul_of_nonneg_left hYT hl]
#print axioms actual
end Vu.DefectActualFirstDriftTransport
