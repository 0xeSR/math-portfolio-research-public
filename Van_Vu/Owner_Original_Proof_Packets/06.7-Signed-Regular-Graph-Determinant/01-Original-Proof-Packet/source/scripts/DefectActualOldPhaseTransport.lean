import scripts.DefectActualAlternatePhaseBridge
import scripts.DefectActualPairCostEnvelope
import scripts.DefectActualWardPoleToTransport
/-! Transfer the controlled alternate numerator back to the old phase:
an exact accepted graph increment, its true mixed covariance, and the
already integrable quadratic phase remainder. The sign is fixed. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualDeletedPairComparison Vu.DefectActualAlternatePhaseBridge Vu.DefectActualSwitchTransportODE
 Vu.DefectActualAlternateFiniteDrift Vu.DefectReversiblePhaseStationarity Vu.DefectActualNativeMomentWindow
 Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryRejection Vu.DefectActualWardPoleToTransport
namespace Vu.DefectActualOldPhaseTransport
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem inc (q:Proposal N d→Prop) (η:ℝ) (hη:0<η) (s:Proposal N d) (hs:guard q s):
  Δ η s=Real.log ‖graphRatio (switchEquiv N d q) graphOf η s‖:=by
  have h:(switchEquiv N d q) s=rawFlip s:=by change restrictedFlip rawFlip q s=rawFlip s;exact if_pos hs.2
  unfold Δ centeredX;rw [sub_sub_sub_cancel_right,←h];exact graphRatio_log_increment _ _ η hη s
theorem algebra (n:ℕ)(a b m p t:ℂ)(B V R:ℝ)
    (ha:‖(n:ℂ)*b‖≤B) (hm:‖(n:ℂ)*m+p‖≤V) (he:(n:ℝ)*‖b-a-t*m‖≤R):
    ‖(n:ℂ)*a-t*p‖≤B+‖t‖*V+R:=by
  have hz:(n:ℂ)*a-t*p=(n:ℂ)*b - t*((n:ℂ)*m+p)-(n:ℂ)*(b-a-t*m):=by ring
  rw [hz];apply (norm_sub_le ..).trans;apply (add_le_add_right (norm_sub_le ..) _).trans
  rw [norm_mul (t:ℂ),norm_mul (n:ℂ) (b-a-t*m),Complex.norm_natCast];exact add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hm (norm_nonneg _))) he
def old (q:Proposal N d→Prop)(η c:ℝ):ℂ:=masked (guard q) (fun s=>base η c s*qval η s)
def new (q:Proposal N d→Prop)(η c:ℝ):ℂ:=masked (guard q) (fun s=>base η c s*((Y η s).re:ℂ))
def mix (q:Proposal N d→Prop)(η c:ℝ):ℂ:=masked (guard q) (fun s=>base η c s*((Real.log ‖graphRatio (switchEquiv N d q) graphOf η s‖):ℂ)*qval η s)
theorem finite (R:ℕ)(η c γ β B V:ℝ)(hd:3≤d)(hη:0<η):
  let q:=admiss R (radius d γ η) (spec N d β η hd);let t:ℂ:=(c:ℂ)*Complex.I
  ‖(N:ℂ)*new q η c‖≤B → ‖(N:ℂ)*mix q η c+pole N d R η c‖≤V →
  ‖(N:ℂ)*old q η c-t*pole N d R η c‖≤B+|c| *V+3*|c|^2*((N:ℝ)*Vu.DefectActualPairCostWindow.avg 2 N d R β γ η hd):=by
  intro q t ha hm
  have he:=Vu.DefectActualAlternatePhaseBridge.residual q η c
  let n:=N;let qv:=qval (N:=N) (d:=d) η
  let mix':=masked (guard q) (fun s=>base η c s*((Δ η s:ℝ):ℂ)*qv s)
  have heq:mix'=mix q η c:=by
    unfold mix' mix masked;apply Finset.expect_congr rfl;intro s _
    by_cases h:guard q s <;> simp only [h,if_pos,if_neg,if_true,if_false];rw [inc q η hη s h]
  have hv:(𝔼 s:Proposal N d,if guard q s then |Δ η s|^2*‖qval η s‖ else 0)=Vu.DefectActualPairCostWindow.avg 2 N d R β γ η hd:=by
    unfold Vu.DefectActualPairCostWindow.avg;apply Finset.expect_congr rfl;intro s _
    change (if guard q s then |Δ η s|^2*‖qval η s‖ else 0)=(if guard q s then Vu.DefectActualSwitchPairProductCosts.test 2 η q s else 0)
    by_cases h:guard q s
    · simp only [if_pos h,inc q η hη s h,qval,Complex.norm_real,Real.norm_eq_abs];rfl
    · simp [h]
  change ‖new q η c-old q η c-t*mix'‖≤3*|c|^2*_ at he
  rw [heq,hv] at he
  have h':(N:ℝ)*‖new q η c-old q η c-t*mix q η c‖≤3*|c|^2*((N:ℝ)*Vu.DefectActualPairCostWindow.avg 2 N d R β γ η hd):=(mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)).trans_eq (by ring)
  have ht:‖t‖=|c|:=by simp [t,Real.norm_eq_abs]
  simpa only [ht] using algebra N _ _ _ _ t B V _ ha hm h'
#print axioms inc
#print axioms algebra
#print axioms finite
end Vu.DefectActualOldPhaseTransport
