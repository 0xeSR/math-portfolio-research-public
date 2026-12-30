import scripts.DefectActualAlternateWardEnergy
import scripts.DefectActualClippedChartGuards
import scripts.DefectActualAlternateJetWindow
/-! Actual finite alternate-phase drift: remove its literal switched
nonlinearity, keep the whole iid graphwise jet, pay only a direct
chart rejection and epsilon times sharp own/cross energy. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualConditionalSwitchDrift Vu.DefectActualDeletedPairComparison
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualAlternateLinearMean Vu.DefectActualConditionalAlternateJet
 Vu.DefectActualAlternateRational Vu.DefectActualAlternateWardEnergy Vu.DefectActualNativeMomentWindow
 Vu.DefectActualBicyclicFlux Vu.DefectActualEdgeResolventMoments Vu.DefectActualClippedChartGuards
 Vu.DefectActualRestrictedTraceTest Vu.DefectActualMesoscopicCompression Vu.DefectActualAlternateCoordinates
 Vu.DefectActualOrdinaryRejection Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualAlternateJetTraceForm Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualAlternateFiniteDrift
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
def Y (η:ℝ) (s:Proposal N d):ℂ:=if h:Admissible s then cavityNumerator (switchedGraph s h) η (newEdge s h) else 0
def V (η:ℝ) (s:Proposal N d):ℂ:=jet (center d η) (p₀ d η) 1 (dev s η (center d η) (p₀ d η))
def S (η:ℝ) (s:Proposal N d):ℝ:=∑i,‖dev s η (center d η) (p₀ d η) i‖^2
theorem real_joint (η:ℝ) (P:Graph N d→Prop) (R:ℕ):
    (𝔼 t:Proposal N d,if Ω R P (graphOf t) then S η t else 0)=stat N d R η P:=by
  rw [Vu.DefectActualOrdinaryBoundaryFlux.proposal_real]
  unfold stat;apply Finset.expect_congr rfl;intro G _
  by_cases hg:Ω R P G
  · have h(g:Edge G)(f:Edge G):graphOf ((proposalEquiv N d).symm ⟨G,g,f⟩)=G:=rfl
    simp only [h,if_pos hg,show good R G ∧ P G from hg,if_true]
    rfl
  · have h(g:Edge G)(f:Edge G):graphOf ((proposalEquiv N d).symm ⟨G,g,f⟩)=G:=rfl
    simp only [h,if_neg hg,if_neg (show ¬(good R G ∧ P G) from hg),Finset.expect_const_zero]
theorem mixed_joint [Nonempty (Graph N d)] (η:ℝ) (R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ):
    masked (fun t=>Ω R P (graphOf t)) (fun t=>F (graphOf t)*V η t)=
       𝔼 G:Graph N d,if good R G then (if P G then F G else 0)*av G η else 0:=by
  unfold masked;rw [proposal_expect];apply Finset.expect_congr rfl;intro G _
  have hh(g f:Edge G):graphOf ((proposalEquiv N d).symm ⟨G,g,f⟩)=G:=rfl
  simp only [hh]
  by_cases hg:good R G
  · by_cases hp:P G
    · simp only [if_pos hg,if_pos hp,if_pos (show Ω R P G from ⟨hg,hp⟩),←Finset.mul_expect];rfl
    · simp only [if_pos hg,if_neg hp,if_neg (show ¬Ω R P G from fun h=>hp h.2),Finset.expect_const_zero,zero_mul]
  · simp only [if_neg hg,if_neg (show ¬Ω R P G from fun h=>hg h.1),Finset.expect_const_zero]
theorem finite:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(η a C γ M:ℝ)(l R:ℕ)(_hN:0<N)(hd:3≤d)(_hη:0<η),
  let r:=radius d γ η;let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P
  r≤l → 4*l+1≤R → 0≤E → 168*E≤1/2 → 0≤M → (∀t:Proposal N d,Ω R P (graphOf t) → ‖V η t‖≤M) →
  ∀F:Graph N d→ℂ,(∀G,‖F G‖≤1) →
  ‖masked (guard q) (fun t=>F (graphOf t)*Y η t)-
    masked (fun t=>Ω R P (graphOf t)) (fun t=>F (graphOf t)*V η t)‖≤K*E*stat N d R η P+M*β₀ R γ η P:=by
  obtain ⟨K,hK,hw⟩:=Vu.DefectActualAlternateAcceptedRemainder.actual;refine ⟨K,hK,?_⟩
  intro N d η a C γ M l R hN hd hη r P E q hr hR hE hsmall hM hV F hF
  let U:=masked (guard q) (fun t=>F (graphOf t)*Y η t)
  let J:=masked (guard q) (fun t=>F (graphOf t)*V η t)
  let W:=masked (fun t=>Ω R P (graphOf t)) (fun t=>F (graphOf t)*V η t)
  have hz:‖U-J‖≤K*E*stat N d R η P:=by
    unfold U J masked;rw [←Finset.expect_sub_distrib,←real_joint,Finset.mul_expect]
    apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro t _
    by_cases hh:guard q t
    · have hg:Ω R P (graphOf t):=⟨hh.2.1.1,hh.2.1.2.1⟩
      simp only [if_pos hh,if_pos hg,←mul_sub,norm_mul,Y,dif_pos hh.1]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans
      exact hw N d t η a C r l R hd hη hr hR hE hsmall hh
    · simp only [if_neg hh,sub_zero,norm_zero]
      by_cases hg:Ω R P (graphOf t)
      · rw [if_pos hg];exact mul_nonneg (mul_nonneg hK hE) (Finset.sum_nonneg (fun i _=>sq_nonneg _))
      · simp only [if_neg hg,mul_zero,le_refl]
  have he:‖W-J‖≤M*β₀ R γ η P:=Vu.DefectActualClippedChartGuards.actual false R γ η M hN (by omega) P _ hM (fun t ht=>by
    rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (hV _ ht))
  have ht:=dist_triangle U J W
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev J W] at ht
  exact ht.trans (add_le_add hz he)
#print axioms real_joint
#print axioms mixed_joint
#print axioms finite
end Vu.DefectActualAlternateFiniteDrift
