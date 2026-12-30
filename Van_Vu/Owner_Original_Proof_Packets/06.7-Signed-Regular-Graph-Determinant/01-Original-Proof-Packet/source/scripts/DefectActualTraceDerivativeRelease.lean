import scripts.DefectActualTraceSourceRelease
import scripts.DefectActualTraceDriftDerivative
import scripts.DefectActualGuardedTraceDrift
/-! Release the source mask on the literal *real* drift derivative
under a complex graph mark; the imaginary-part projection cannot be
moved outside the expectation. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualClippedChartGuards Vu.DefectActualBicyclicFlux Vu.DefectActualTwoSidedStarBudget
 Vu.DefectActualTraceSourceRelease Vu.DefectActualGuardedTraceDrift Vu.DefectUniformGraphTransportLedger
 Vu.DefectUniformGraphEndpoint Vu.DefectActualTreeCavityNormalization Vu.DefectActualPotentialDeriv
namespace Vu.DefectActualTraceDerivativeRelease
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def test {N d:ℕ} (G:Graph N d)(η:ℝ):ℂ:=((kappa d η/(2*(N:ℝ))*centeredLogDerivative N d η G:ℝ):ℂ)
theorem imag_mark {A:Type*} (f e:A→ℂ) (hf:∀s,‖f s‖≤1):
  ∃F:A→ℂ,(∀s,‖F s‖≤1) ∧∀s,F s*e s=f s*((e s).im:ℂ):=by
  let F:=fun s=>f s*((e s).im:ℂ)/(e s)
  refine ⟨F,?_,?_⟩
  · intro s;by_cases he:e s=0
    · simp [F,he]
    · unfold F;rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (norm_pos_iff.mpr he),one_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf s)).trans (Complex.abs_im_le_norm _)
  · intro s;by_cases he:e s=0
    · simp [F,he]
    · exact div_mul_cancel₀ _ he
theorem finite (N d R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (hl:1/(N:ℝ)≤η)
    (hF:∀G,‖F G‖≤1) (hP:mass (fun G:Graph N d=>good R G ∧ ¬P G)≤2/(N:ℝ)^4):
    (N:ℝ)*‖masked (good R) (fun G=>F G*test G η)-masked (Ω R P) (fun G=>F G*test G η)‖≤2*|kappa d η|:=by
  let e:=fun G:Graph N d=>drift G η;obtain ⟨f,hf,he⟩:=imag_mark F e hF
  let k:ℂ:=(kappa d η:ℂ)/2
  have htest(G:Graph N d):test G η=k*((e G).im:ℂ):=by
    have hz:=congrArg Complex.ofReal (Vu.DefectActualTraceDriftDerivative.actual G η hN hd hη).symm
    change test G η=(((-(kappa d η:ℂ)*Complex.I)*e G/2).re:ℂ) at hz
    rw [hz];unfold k
    rw [←Complex.ofReal_ofNat (n:=2),Complex.div_ofReal_re,Complex.ofReal_div,Complex.mul_re]
    simp [Complex.mul_I_re,Complex.mul_I_im];ring
  have mask(p:Graph N d→Prop):masked p (fun G=>F G*test G η)=k*masked p (fun G=>f G*e G):=by
    unfold masked;rw [Finset.mul_expect];apply Finset.expect_congr rfl;intro G _
    by_cases h:p G <;> simp only [h,if_true,if_false,mul_zero]
    rw [htest,he];ring
  have hh:=Vu.DefectActualTraceSourceRelease.finite N d R P f η hN hd hη hl hf hP
  change (N:ℝ)*‖masked (good R) (fun G=>f G*e G)-masked (Ω R P) (fun G=>f G*e G)‖≤4 at hh
  rw [mask,mask,←mul_sub,norm_mul,←mul_assoc,mul_comm (N:ℝ) ‖k‖,mul_assoc]
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg k)).trans_eq
  unfold k;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat];ring
#print axioms imag_mark
#print axioms finite
end Vu.DefectActualTraceDerivativeRelease
