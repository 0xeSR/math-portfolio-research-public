import scripts.DefectActualGuardedTraceDrift
import scripts.DefectActualAlternateRealProjection
import scripts.DefectActualTraceDriftDerivative
/-! Project the accepted complex determinant drift against a complex
graph mark without moving Re through expectation; the real trace term
is exactly the centered logdet derivative. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualWeightedCross Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualDeletedPairComparison Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualSimpleSwitchRatio Vu.DefectActualAlternatePhaseBridge Vu.DefectActualGuardedTraceDrift
 Vu.DefectActualAlternateRealProjection Vu.DefectActualTraceScaledPoint Vu.DefectActualPotentialDeriv
 Vu.DefectUniformGraphTransportLedger Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualProjectedTraceDrift
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def realJ (η:ℝ) (s:Proposal N d):ℂ:=((j η s).re:ℂ)
def deriv (η:ℝ) (G:Graph N d):ℂ:=((kappa d η/(2*(N:ℝ))*centeredLogDerivative N d η G:ℝ):ℂ)
theorem accepted (q:Proposal N d→Prop) (η:ℝ) (hη:0<η) (s:Proposal N d) (h:guard q s):
    realJ η s=((graphRatio (switchEquiv N d q) graphOf η s-1).re:ℂ)+2*((oldQ η s).re:ℂ):=by
  unfold realJ;rw [literal s η hη q h,Complex.add_re,Complex.ofReal_add]
  congr 1;rw [←Complex.ofReal_ofNat (n:=2),Complex.re_ofReal_mul,Complex.ofReal_mul]
theorem finite (R:ℕ) (η γ B:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1) (hB:0≤B)
   (hg:Nonempty (Graph N d)) (P:Graph N d→Prop) (F:Graph N d→ℂ) (hF:∀G,‖F G‖≤1)
   (hcap:∀G,Ω R P G→∀i j,‖resolvent G η i j‖≤B):
   let q:=admiss R (radius d γ η) P
   (N:ℝ)*‖masked (guard q) (fun s=>F (graphOf s)*realJ η s)-masked (Ω R P) (fun G=>F G*deriv η G)‖≤
     (N:ℝ)*K B*β₀ R γ η P+4*(N:ℝ)*energy N d R η+32*(1+B+Vu.DefectActualQuadraticTraceIntegral.stat N d R η):=by
  intro q
  let H:=(fun F':Graph N d→ℂ=>masked (guard q) (fun s=>F' (graphOf s)*j η s)-masked (Ω R P) (fun G=>F' G*proxy G η))
  have hh(G:Graph N d):((proxy G η).re:ℂ)=deriv η G:=congrArg Complex.ofReal (Vu.DefectActualTraceDriftDerivative.actual G η hN hd hη)
  simp_rw [←hh];unfold realJ;rw [proj,proj]
  rw [show (_ - _ :ℂ) = (H F+star (H (fun G=>star (F G))))/2 from by unfold H;rw [star_sub];ring]
  apply re_bound (Vu.DefectActualGuardedTraceDrift.finite R η γ B hN hd hη h1 hB hg P F hF hcap)
      (Vu.DefectActualGuardedTraceDrift.finite R η γ B hN hd hη h1 hB hg P (fun G=>star (F G)) (fun G=>by simpa only [norm_star] using hF G) hcap)
#print axioms accepted
#print axioms finite
end Vu.DefectActualProjectedTraceDrift
