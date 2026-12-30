import scripts.DefectActualConditionalSwitchDrift
/-! Full stationary simple-switch determinant includes rejections; the
actual conditional mean is the explicit resolvent drift *minus the exact
rejected bare-polynomial moment*, with a one-sided absolute bound for the
boundary term. This does not assume exact reversibility after filtering. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualAcceptedDrift
open Vu.DefectActualWeightedCross Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments
  Vu.DefectActualSimpleSwitchRatio Vu.DefectActualConditionalSwitchDrift
variable {N d : ℕ} (g : RegularGraph N d)
def proposal (e f : Edge g) : Proposal N d := (proposalEquiv N d).symm ⟨g,e,f⟩
def accepted (q : Proposal N d→Prop) (e f : Edge g) : Prop :=
  Admissible (proposal g e f) ∧ q (proposal g e f) ∧ q (rawFlip (proposal g e f))
def actual (q : Proposal N d→Prop) (η : ℝ) (e f : Edge g) : ℂ :=
  graphRatio (switchEquiv N d q) graphOf η (proposal g e f)-1
def loss (q : Proposal N d→Prop) (η : ℝ) (e f : Edge g) : ℂ :=
  if accepted g q e f then 0 else bare g η e f

theorem bare_literal (η : ℝ) (e f : Edge g) :
    bare g η e f=(forwardCompression (proposal g e f) η).det-1 := by
  rw [actual_switch_det_polynomial]
  rfl

theorem actual_cases (q : Proposal N d→Prop) (η : ℝ) (hη : 0<η) (e f : Edge g) :
    actual g q η e f=bare g η e f-loss g q η e f := by
  let s:=proposal g e f
  by_cases h : accepted g q e f
  · rw [loss,if_pos h,sub_zero,actual,bare_literal]
    exact congrArg (fun x:ℂ=>x-1)
      (graphRatio_accepted_compression s q η hη h.1 h.2)
  · have hf : (switchEquiv N d q) s=s := by
      change restrictedFlip rawFlip q s=s
      by_cases hh : q s ∧ q (rawFlip s)
      · have hn : ¬Admissible s := fun ha=>h ⟨ha,hh⟩
        simp [restrictedFlip,hh,rawFlip,hn]
      · simp [restrictedFlip,hh]
    have he:=graphRatio_reject (switchEquiv N d q) graphOf η hη s (by rw [hf])
    rw [loss,if_neg h,sub_self,actual]
    exact sub_eq_zero.mpr he

theorem rejected_loss_bound (q : Proposal N d→Prop) (η R : ℝ)
    (hR : ∀ e f,¬accepted g q e f → ‖bare g η e f‖≤R) :
    ‖B g (loss g q η)‖ ≤ R*(𝔼 e : Edge g,𝔼 f : Edge g,
      if accepted g q e f then (0:ℝ) else 1) := by
  unfold B
  rw [Finset.mul_expect]
  calc
    _ ≤ 𝔼 e : Edge g,‖𝔼 f : Edge g,loss g q η e f‖ := RCLike.norm_expect_le (K:=ℝ)
    _ ≤ _ := by
      apply Finset.expect_le_expect
      intro e _
      rw [Finset.mul_expect]
      apply (RCLike.norm_expect_le (K:=ℝ)).trans
      apply Finset.expect_le_expect
      intro f _
      by_cases hh : accepted g q e f
      · simp [loss,hh]
      · simpa [loss,hh] using hR e f hh

theorem exact_actual_conditional_drift (q : Proposal N d→Prop) (η : ℝ)
    (hd : 0<d) (hN : 0<N) (hη : 0<η) :
    B g (actual g q η) =
      (Vu.DefectSwitchingAlgebra.tracePolynomial
        ((1+((η:ℂ)*Complex.I)*signal g η)/(d:ℂ)) (signal g η)-1)/2-
        2*M g (cavityNumerator g η)+4*R0 (N:=N) (d:=d) η+
        8*R0 (N:=N) (d:=d) η*(signal g η-(1+((η:ℂ)*Complex.I)*signal g η)/(d:ℂ))+
        2*(T0 g η-T2 g η)-B g (loss g q η) := by
  have hh : actual g q η=bare g η-loss g q η := funext (fun e=>funext (actual_cases g q η hη e))
  rw [hh,Bsub,exact_conditional_drift g η hd hN hη]

#print axioms bare_literal
#print axioms actual_cases
#print axioms rejected_loss_bound
#print axioms exact_actual_conditional_drift
end Vu.DefectActualAcceptedDrift
