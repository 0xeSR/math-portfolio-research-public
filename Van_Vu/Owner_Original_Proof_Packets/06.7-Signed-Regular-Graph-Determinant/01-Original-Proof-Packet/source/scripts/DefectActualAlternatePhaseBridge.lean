import scripts.DefectActualAlternateRealProjection
import scripts.DefectCompactHeightTransport
/-! Switch the phase, not the observable: the alternate graph's phase
against the old edge numerator is exactly the already controlled new
numerator at the original phase. The old-phase term differs by the
signed first-order mixed covariance and a bounded second-order error. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualDeletedPairComparison Vu.DefectActualConditionalSwitchDrift Vu.DefectActualAlternateFiniteDrift
 Vu.DefectActualCappedEdgeMoment Vu.DefectActualAlternateRealProjection Vu.DefectActualAlternateCoordinates
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectCompactHeightTransport
namespace Vu.DefectActualAlternatePhaseBridge
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
def oldQ (η:ℝ) (s:Proposal N d):ℂ:=cavityNumerator (graphOf s) η (firstEdge s)
theorem value (s:Proposal N d) (h:Admissible s) (η:ℝ):oldQ η (rawFlip s)=Y η s:=by
  simp only [rawFlip,dif_pos h,Y];rfl
theorem exact_switch (η:ℝ) (q:Proposal N d→Prop) (F:Graph N d→ℂ):
    masked (guard q) (fun s=>F (graphOf (rawFlip s))*((oldQ η s).re:ℂ))=
      masked (guard q) (fun s=>F (graphOf s)*((Y η s).re:ℂ)):=by
  unfold masked
  apply Fintype.expect_equiv ((rawFlip_involutive N d).toPerm _)
  intro s
  change _=(if guard q (rawFlip s) then F (graphOf (rawFlip s))*((Y η (rawFlip s)).re:ℂ) else 0)
  rw [if_congr (guard_inv q s) rfl rfl]
  by_cases h:guard q s
  · rw [if_pos h,if_pos h]
    have hv:=value (rawFlip s) ((guard_inv q s).mpr h).1 η
    rw [(rawFlip_involutive N d) s] at hv;exact congrArg (fun z:ℂ=>F (graphOf (rawFlip s))*(z.re:ℂ)) hv
  · rw [if_neg h,if_neg h]
def Δ (η:ℝ) (s:Proposal N d):ℝ:=centeredX η (graphOf (rawFlip s))-centeredX η (graphOf s)
def base (η c:ℝ) (s:Proposal N d):ℂ:=phase c (centeredX η (graphOf s))
def qval (η:ℝ) (s:Proposal N d):ℂ:=(oldQ η s).re
theorem residual (q:Proposal N d→Prop) (η c:ℝ):
 let F:=base (N:=N) (d:=d) η c;let ω:ℂ:=(c:ℂ)*Complex.I
 let old:=masked (guard q) (fun s=>F s*qval η s)
 let new:=masked (guard q) (fun s=>F s*((Y η s).re:ℂ))
 let mix:=masked (guard q) (fun s=>F s*((Δ η s:ℝ):ℂ)*qval η s)
 ‖new-old-ω*mix‖≤3*|c|^2*(𝔼 s:Proposal N d,if guard q s then |Δ η s|^2*‖qval η s‖ else 0):=by
  intro F ω old new mix
  have m_eq:new=masked (guard q) (fun s=>phase c (centeredX η (graphOf (rawFlip s)))*qval η s):=(exact_switch η q (fun G=>phase c (centeredX η G))).symm
  have hF(s:Proposal N d):‖F s‖=1:=phase_norm ..
  have hp(s:Proposal N d):phase c (centeredX η (graphOf (rawFlip s)))=F s*phase c (Δ η s):=by
    change _=phase c (centeredX η (graphOf s))*phase c (Δ η s);rw [←phase_add];congr 1;unfold Δ;ring
  rw [m_eq];unfold old mix masked;rw [Finset.mul_expect,←Finset.expect_sub_distrib,←Finset.expect_sub_distrib,Finset.mul_expect]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro s _
  by_cases h:guard q s
  · simp only [if_pos h,hp]
    have he:F s*phase c (Δ η s)*qval η s-F s*qval η s-ω*(F s*((Δ η s:ℝ):ℂ)*qval η s)=F s*firstRemainder c (Δ η s)*qval η s:=by
      unfold firstRemainder ω;ring
    rw [he,norm_mul,norm_mul,hF,one_mul]
    exact (mul_le_mul_of_nonneg_right (firstRemainder_bound c (Δ η s)) (norm_nonneg _)).trans_eq (by ring)
  · simp [h]
#print axioms value
#print axioms exact_switch
#print axioms residual
end Vu.DefectActualAlternatePhaseBridge
