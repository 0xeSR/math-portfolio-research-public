import scripts.DefectActualTransformedLedger
import scripts.DefectActualChartFullProxy
import scripts.DefectActualQuadraticTraceIntegral
/-! Directly on the absolute original-graph/proposal law, compare a full
physical linear proxy to its unique singular component; its error is
integrably small uniformly across all support charts and bounded marks. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectUniformGraphEndpoint
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualRestrictedTraceTest Vu.DefectActualMesoscopicCompression
 Vu.DefectActualClippedChartGuards Vu.DefectActualChartFullProxy Vu.DefectActualCrossProductBudget
 Vu.DefectActualCrossRows Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualTransformedCovariance Vu.DefectActualTransformedLedger Vu.DefectActualRawCovarianceLedger
 Vu.DefectActualOldOnlyWard Vu.DefectKestenMcKayCavityGlue Vu.DefectCrossProductStability
 Vu.DefectActualBicyclicFlux Vu.DefectActualQuadraticTraceTail Vu.DefectActualOldMarkedCavity
namespace Vu.DefectActualIidProxyLedger
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem at_pair (G:Graph N d) (η:ℝ) (e f:OrientedEdge G) (x y:Bool):
    Vu.DefectActualCrossProductBudget.L (mk G (e,f)) η x y=transformed G η (cavityU d η) x y e f:=by
  unfold Vu.DefectActualCrossProductBudget.L rowTransform transformed
  apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
  by_cases ha:x=a <;> by_cases hb:y=b <;> simp only [weight,U,g,ha,hb,if_pos,if_neg,if_true,if_false]
  all_goals cases a <;> cases b <;> rfl
def av (G:Graph N d) (η:ℝ) (sb x y u v:Bool):ℂ:=
  if sb then sl G η (cavityU d η) x u y v else ol G η (cavityU d η) x u y v
def target (G:Graph N d) (η:ℝ) (sb x y u v:Bool):ℂ:=
   if sb then (1+((cavityU d η:ℝ):ℂ)^2)^2*lead G η x u y v else 0
theorem iid (R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ) (η:ℝ) (sb x y u v:Bool) [Nonempty (Graph N d)]:
  masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*lin η sb x y u v s)=
     𝔼 G:Graph N d,if Ω R P G then F G*av G η sb x y u v else 0:=by
  unfold masked;rw [proposal_expect];apply Finset.expect_congr rfl;intro G _
  have hg(e f:OrientedEdge G):graphOf ((proposalEquiv N d).symm ⟨G,e,f⟩)=G:=rfl
  by_cases hh:Ω R P G
  · simp only [hg,if_pos hh,←Finset.mul_expect]
    congr 1;cases sb <;> unfold av <;> simp only [Bool.false_eq_true,if_false,if_true]
    all_goals apply Finset.expect_congr rfl;intro e _;apply Finset.expect_congr rfl;intro f _
    · change (Vu.DefectActualCrossProductBudget.L (mk G (e,f)) η x y)*op false (Vu.DefectActualCrossProductBudget.L (mk G (e,f)) η u v)=_
      rw [at_pair,at_pair];rfl
    · change (Vu.DefectActualCrossProductBudget.L (mk G (e,f)) η x y)*op true (Vu.DefectActualCrossProductBudget.L (mk G (e,f)) η u v)=_
      rw [at_pair,at_pair];rfl
  · simp only [hg,if_neg hh,Finset.expect_const_zero]
theorem row (G:Graph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1) (sb x y u v:Bool):
   ‖(N:ℂ)*av G η sb x y u v-target G η sb x y u v‖≤48*stat G η:=by
  have ht:|cavityU d η|≤1:=by simpa [g] using cavity_norm d η hd hη
  obtain ⟨h₁,h₂⟩:=bounds G η _ hN (by omega) hη h1 ht x u y v
  cases sb
  · simpa [av,target] using h₁
  · simp only [av,target,if_true];apply h₂.trans;unfold stat
    linarith only [norm_nonneg (signal G η),show 0≤size G η from norm_nonneg _]
theorem actual (R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ) (η B:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1)
   (hB:0≤B) [Nonempty (Graph N d)] (hF:∀G,‖F G‖≤1) (hcap:∀G:Graph N d,Ω R P G→‖signal G η‖≤B) (sb x y u v:Bool):
    ‖(N:ℂ)*masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*lin η sb x y u v s)-
       (𝔼 G:Graph N d,if Ω R P G then F G*target G η sb x y u v else 0)‖≤
       48*(1+B+Vu.DefectActualQuadraticTraceIntegral.stat N d R η):=by
  rw [iid,Finset.mul_expect,←Finset.expect_sub_distrib]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans
  unfold Vu.DefectActualQuadraticTraceIntegral.stat
  rw [←Fintype.expect_const (ι:=Graph N d) (1+B),←Finset.expect_add_distrib,Finset.mul_expect]
  apply Finset.expect_le_expect;intro G _
  by_cases h:Ω R P G
  · simp only [if_pos h,if_pos h.1,mul_left_comm (N:ℂ),←mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hF G)).trans
    apply (row G η hN hd hη h1 sb x y u v).trans
    unfold stat;linarith only [hcap G h]
  · simp only [if_neg h,mul_zero,sub_self,norm_zero]
    have hs:0≤size G η:=norm_nonneg _
    by_cases hg:good R G
    · rw [if_pos hg];positivity
    · rw [if_neg hg];positivity
#print axioms at_pair
#print axioms iid
#print axioms row
#print axioms actual
end Vu.DefectActualIidProxyLedger
