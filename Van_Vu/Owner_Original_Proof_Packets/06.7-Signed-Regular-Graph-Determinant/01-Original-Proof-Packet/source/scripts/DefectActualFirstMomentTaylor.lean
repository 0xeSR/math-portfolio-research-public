import scripts.DefectActualTransportVarianceSplice
import scripts.DefectActualProjectedTraceDrift
import scripts.DefectActualOldPhaseTransport
import scripts.DefectActualProjectedHoloLog
import scripts.DefectActualCubicTransportEnvelope
/-! Genuine phase-weighted Taylor estimate for the real first switch
increment. The old numerator is retained twice, the holomorphic square
once with coefficient one half. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualDeletedPairComparison
 Vu.DefectActualSimpleSwitchRatio Vu.DefectActualAlternatePhaseBridge Vu.DefectActualWardPoleToTransport
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualProjectedTraceDrift
namespace Vu.DefectActualFirstMomentTaylor
variable {N d:ℕ}
def first (q:Proposal N d→Prop) (η c:ℝ):ℂ:=Vu.DefectActualTransportVarianceSplice.avg q η c (fun s=>(Vu.DefectActualTransportVarianceSplice.a η q s:ℂ))
def J (q:Proposal N d→Prop) (η c:ℝ):ℂ:=Vu.DefectActualTransportVarianceSplice.avg q η c (realJ η)
def cost (q:Proposal N d→Prop) (η:ℝ) (s:Proposal N d):ℂ:=
 let D:=graphRatio (switchEquiv N d q) graphOf η s
 ((Real.log ‖D‖-(D-1-(Vu.DefectActualHolomorphicLogCost.v η s)^2/2).re:ℝ):ℂ)
theorem exact_cost (q:Proposal N d→Prop) (η c:ℝ) (hη:0<η):
 first q η c-J q η c+2*Vu.DefectActualOldPhaseTransport.old q η c+Vu.DefectActualProjectedHoloLog.obs q η c/2 =
 Vu.DefectActualTransportVarianceSplice.avg q η c (cost q η):=by
 unfold first J Vu.DefectActualOldPhaseTransport.old Vu.DefectActualProjectedHoloLog.obs Vu.DefectActualTransportVarianceSplice.avg masked
 rw [Finset.mul_expect,Finset.expect_div,←Finset.expect_sub_distrib,←Finset.expect_add_distrib,←Finset.expect_add_distrib]
 apply Finset.expect_congr rfl;intro s _;by_cases h:guard q s
 · simp only [if_pos h,accepted q η hη s h,cost,Vu.DefectActualTransportVarianceSplice.a,Complex.sub_re,Complex.ofReal_sub,Complex.div_ofNat_re,Complex.ofReal_div,Complex.ofReal_ofNat,qval]
   unfold F Vu.DefectActualAlternatePhaseBridge.base;ring
 · simp [h]
theorem finite (R:ℕ)(η c β γ:ℝ)(hd:3≤d)(hη:0<η):
 let q:=admiss R (radius d γ η) (spec N d β η hd)
 ‖first q η c-J q η c+2*Vu.DefectActualOldPhaseTransport.old q η c+Vu.DefectActualProjectedHoloLog.obs q η c/2‖≤
   Vu.DefectActualCubicMomentWindow.avg false N d R β γ η hd:=by
 intro q;rw [exact_cost q η c hη]
 unfold Vu.DefectActualTransportVarianceSplice.avg masked Vu.DefectActualCubicMomentWindow.avg
 apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro s _
 change ‖(if guard q s then F η c (graphOf s)*cost q η s else 0)‖≤(if guard q s then Vu.DefectActualCubicMomentWindow.test false η q s else 0)
 by_cases h:guard q s
 · simp only [if_pos h,norm_mul,F,phase_norm,one_mul,cost,Complex.norm_real,Real.norm_eq_abs];rfl
 · simp [h]
theorem combine (n:ℕ) (x j o h g p t:ℂ) (A B C D:ℝ)
  (hx:(n:ℝ)*‖x-j+2*o+h/2‖≤A) (hj:‖(n:ℂ)*j-g‖≤B)
  (ho:‖(n:ℂ)*o-t*p‖≤C) (hh:(n:ℝ)*‖h‖≤D):
  ‖(n:ℂ)*x-(g-2*t*p)‖≤A+B+2*C+D/2:=by
 let z:=(n:ℂ)* (x-j+2*o+h/2)
 have hz:‖z‖≤A:=by simpa only [z,norm_mul,Complex.norm_natCast] using hx
 have he:(n:ℂ)*x-(g-2*t*p)=z+((n:ℂ)*j-g)-2*((n:ℂ)*o-t*p)-(n:ℂ)*h/2:=by unfold z;ring
 rw [he];apply (norm_sub_le ..).trans;apply (add_le_add_right (norm_sub_le ..) _).trans
 apply (add_le_add_right (add_le_add_right (norm_add_le ..) _) _).trans
 rw [norm_mul (2:ℂ),Complex.norm_ofNat,norm_div,norm_mul (n:ℂ) h,Complex.norm_natCast,Complex.norm_ofNat]
 linarith only [hz,hx,hj,ho,hh]
#print axioms exact_cost
#print axioms finite
#print axioms combine
end Vu.DefectActualFirstMomentTaylor
