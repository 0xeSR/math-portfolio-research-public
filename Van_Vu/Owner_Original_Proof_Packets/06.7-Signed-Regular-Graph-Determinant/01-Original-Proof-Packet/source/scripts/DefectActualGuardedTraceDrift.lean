import scripts.DefectActualPhysicalTraceDrift
import scripts.DefectActualAlternatePhaseBridge
import scripts.DefectActualAcceptedDrift
import scripts.DefectActualCovarianceTransportEnvelope
/-! Native unconditional graph and iid-marked proposal drift estimate,
with the old numerator retained for the genuine phase reversal. Guard
rejection is estimated at O(beta), not by an underspecified Taylor law. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualWeightedCross Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards
 Vu.DefectActualOrdinaryRejection Vu.DefectActualLocalStarScale Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualCappedEdgeMoment Vu.DefectActualAlternateRational
 Vu.DefectActualPhysicalTraceDrift Vu.DefectActualTraceRootCoercivity Vu.DefectActualTreeCavityNormalization
 Vu.DefectUniformGraphTransportLedger Vu.DefectActualDeletedPairComparison Vu.DefectActualTraceScaledPoint
 Vu.DefectActualSimpleSwitchRatio Vu.DefectActualAlternatePhaseBridge
namespace Vu.DefectActualGuardedTraceDrift
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def j (η:ℝ) (s:Proposal N d):ℂ:=bare (graphOf s) η (firstEdge s) (secondEdge s)+2*oldQ η s
def proxy (G:Graph N d) (η:ℝ):ℂ:=(-(kappa d η:ℂ)*Complex.I)*(signal G η-center d η)/2
def K (B:ℝ):ℝ:=2*(1+4*B)^2+1+2*(B+2*B^2)
theorem literal (s:Proposal N d) (η:ℝ) (hη:0<η) (q:Proposal N d→Prop) (h:guard q s):
  j η s=(graphRatio (switchEquiv N d q) graphOf η s-1)+2*oldQ η s:=by
  unfold j;congr 1
  have he:Vu.DefectActualAcceptedDrift.proposal (graphOf s) (firstEdge s) (secondEdge s)=s:=(proposalEquiv N d).symm_apply_apply s
  rw [Vu.DefectActualAcceptedDrift.bare_literal,he,graphRatio_accepted_compression _ _ _ hη h.1 h.2]
theorem cap (s:Proposal N d) (η B:ℝ) (hB:0≤B) (hb:∀i j,‖resolvent (graphOf s) η i j‖≤B):‖j η s‖≤K B:=by
  let G:=graphOf s;let e:=firstEdge s;let f:=secondEdge s
  obtain ⟨hx,hy,hz⟩:=Vu.DefectActualRestrictedTraceTest.caps G η B hB hb (e,f)
  have hw:‖bare G η e f‖≤2*(1+4*B)^2+1:=by
    change ‖(Vu.DefectActualMesoscopicCompression.X G η (e,f))^2-(Vu.DefectActualMesoscopicCompression.Y G η (e,f))*(Vu.DefectActualMesoscopicCompression.Z G η (e,f))-1‖≤_
    apply (norm_sub_le ..).trans;apply (add_le_add_right (norm_sub_le ..) _).trans;rw [norm_pow,norm_mul,norm_one]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,mul_le_mul hy hz (norm_nonneg _) (by positivity)]
  have ho:‖oldQ η s‖≤B+2*B^2:=by
    change ‖(1-p G η e)*p G η e+u G η e*v G η e‖≤_
    have hp:‖p G η e‖≤B:=hb _ _;have hu:‖u G η e‖≤B:=hb _ _;have hv:‖v G η e‖≤B:=hb _ _
    have he:‖1-p G η e‖≤1+B:=by simpa only [norm_one] using (norm_sub_le 1 (p G η e)).trans (add_le_add_left hp _)
    apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
    nlinarith only [mul_le_mul he hp (norm_nonneg _) (by positivity),mul_le_mul hu hv (norm_nonneg _) hB]
  unfold j K;apply (norm_add_le ..).trans;rw [norm_mul,Complex.norm_ofNat];linarith only [hw,ho]
theorem joined (R:ℕ) (η:ℝ) [Nonempty (Graph N d)] (hN:0<N) (hd:0<d) (P:Graph N d→Prop) (F:Graph N d→ℂ):
  masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*j η s)=
    masked (Ω R P) (fun G=>F G*(B G (bare G η)+2*M G (cavityNumerator G η))):=by
  unfold masked;rw [proposal_expect];apply Finset.expect_congr rfl;intro G _
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hG(e f:OrientedEdge G):graphOf ((proposalEquiv N d).symm ⟨G,e,f⟩)=G:=rfl
  simp only [hG];by_cases h:Ω R P G
  · simp only [if_pos h,←Finset.mul_expect]
    congr 1
    change (𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,(bare G η e f+2*cavityNumerator G η e))=_
    simp only [Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect]
  · simp [h]
set_option maxHeartbeats 1000000 in
theorem finite (R:ℕ) (η γ B:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1) (hB:0≤B)
   (hg:Nonempty (Graph N d)) (P:Graph N d→Prop) (F:Graph N d→ℂ) (hF:∀G,‖F G‖≤1)
   (hcap:∀G,Ω R P G→∀i j,‖resolvent G η i j‖≤B):
   let q:=admiss R (radius d γ η) P;let U:=masked (guard q) (fun s=>F (graphOf s)*j η s)
   let L:=masked (Ω R P) (fun G=>F G*proxy G η)
   (N:ℝ)*‖U-L‖≤(N:ℝ)*K B*β₀ R γ η P+4*(N:ℝ)*energy N d R η+32*(1+B+Vu.DefectActualQuadraticTraceIntegral.stat N d R η):=by
  intro q U L;letI:=hg
  let W:=masked (fun s=>Ω R P (graphOf s)) (fun s=>F (graphOf s)*j η s)
  have hwu:‖W-U‖≤K B*β₀ R γ η P:=Vu.DefectActualClippedChartGuards.actual false R γ η (K B) hN (by omega) P _ (by unfold K;positivity) (fun s h=>by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (cap s η B hB (hcap _ h)))
  have hW:W-L=masked (Ω R P) (fun G=>F G*Vu.DefectActualPhysicalTraceDrift.residual G η):=by
    unfold W L;rw [joined R η hN (by omega),masked,masked,masked,←Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl;intro G _;by_cases h:Ω R P G <;> simp only [h,if_true,if_false,sub_zero]
    unfold Vu.DefectActualPhysicalTraceDrift.residual proxy;ring
  have hs(G:Graph N d)(h:Ω R P G):‖signal G η‖≤B:=Vu.DefectActualPhysicalCovarianceReduction.signal_norm G η B hN (by omega) (fun i=>hcap G h i i)
  have hwl:(N:ℝ)*‖W-L‖≤4*(N:ℝ)*energy N d R η+32*(1+B+Vu.DefectActualQuadraticTraceIntegral.stat N d R η):=by
    rw [hW,masked]
    apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K:=ℝ)) (Nat.cast_nonneg N)).trans
    rw [Finset.mul_expect,energy,Vu.DefectActualQuadraticTraceIntegral.stat,Finset.mul_expect,←Fintype.expect_const (ι:=Graph N d) (1+B),←Finset.expect_add_distrib,Finset.mul_expect,←Finset.expect_add_distrib]
    apply Finset.expect_le_expect;intro G _
    by_cases h:Ω R P G
    · simp only [if_pos h,if_pos h.1,norm_mul]
      apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hF _)) (Nat.cast_nonneg N)).trans
      apply (bound G η hN hd hη h1).trans
      unfold Vu.DefectActualRawCovarianceLedger.stat;linarith only [hs G h]
    · rw [if_neg h,norm_zero,mul_zero];split <;> first | positivity | (unfold Vu.DefectActualQuadraticTraceTail.size;positivity)
  have ht:=dist_triangle U W L;simp only [dist_eq_norm] at ht;rw [norm_sub_rev U W] at ht
  have hy:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)
  linarith only [hy,mul_le_mul_of_nonneg_left hwu (Nat.cast_nonneg N),hwl]
#print axioms literal
#print axioms cap
#print axioms joined
#print axioms finite
end Vu.DefectActualGuardedTraceDrift
