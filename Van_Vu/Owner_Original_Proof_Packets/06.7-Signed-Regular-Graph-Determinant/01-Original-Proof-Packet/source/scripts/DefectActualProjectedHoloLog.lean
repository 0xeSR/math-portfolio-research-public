import scripts.DefectActualHolomorphicLogContraction
import scripts.DefectActualHoloCostEnvelope
import scripts.DefectActualWardPoleToTransport
/-! Final holomorphic square in Re log det: both complex frequencies
are controlled and no spurious 1/eta coefficient is introduced. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualDeletedPairComparison
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualHolomorphicLogCost Vu.DefectActualWardPoleToTransport
 Vu.DefectActualRealCovarianceProjection Vu.DefectActualAlternateRealProjection
namespace Vu.DefectActualProjectedHoloLog
variable {N d:ℕ}
def raw (q:Proposal N d→Prop) (η c:ℝ) (x:Proposal N d→ℂ):ℂ:=masked (guard q) (fun s=>F η c (graphOf s)*(x s)^2)
def obs (q:Proposal N d→Prop)(η c:ℝ):ℂ:=masked (guard q) (fun s=>F η c (graphOf s)*(((v η s)^2).re:ℂ))
theorem finite (R:ℕ)(η γ β c M:ℝ)(hd:3≤d)
 (h:∀u:ℝ,u=c ∨ u= -c→∀i j k t:Fin 4,i≠j→k≠t→ ‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η u hd false i j k t‖≤M):
  let P:=spec N d β η hd;let q:=admiss R (radius d γ η) P
  (N:ℝ)*‖obs q η c‖≤(N:ℝ)*Vu.DefectActualHoloCostWindow.avg N d R β γ η hd+64*M:=by
  intro P q
  have err(u:ℝ):‖raw q η u (v η)-raw q η u (w η)‖≤Vu.DefectActualHoloCostWindow.avg N d R β γ η hd:=by
    unfold raw masked;rw [←Finset.expect_sub_distrib];apply (RCLike.norm_expect_le (K:=ℝ)).trans
    unfold Vu.DefectActualHoloCostWindow.avg;apply Finset.expect_le_expect;intro s _
    change ‖(if guard q s then _ else 0)-(if guard q s then _ else 0)‖≤(if guard q s then _ else 0)
    by_cases hh:guard q s <;> simp only [hh,if_true,if_false,←mul_sub,norm_mul,F,phase_norm,one_mul,sub_zero,norm_zero,le_refl]
  have hc(u:ℝ)(hu:u=c ∨ u= -c):
      (N:ℝ)*‖raw q η u (v η)‖≤(N:ℝ)*Vu.DefectActualHoloCostWindow.avg N d R β γ η hd+64*M:=by
    have hw:=Vu.DefectActualHolomorphicLogContraction.finite R η γ β u M hd (h u hu)
    change ‖(N:ℂ)*raw q η u (w η)‖≤64*M at hw;rw [norm_mul,Complex.norm_natCast] at hw
    have hx:=norm_add_le (raw q η u (v η)-raw q η u (w η)) (raw q η u (w η));rw [sub_add_cancel] at hx
    nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N),mul_le_mul_of_nonneg_left (err u) (Nat.cast_nonneg N),hw]
  have hF(s:Proposal N d):star (F η c (graphOf s))=F η (-c) (graphOf s):=neg_phase c _
  unfold obs;rw [proj];simp_rw [hF]
  exact re_bound (hc c (Or.inl rfl)) (hc (-c) (Or.inr rfl))
#print axioms finite
end Vu.DefectActualProjectedHoloLog
