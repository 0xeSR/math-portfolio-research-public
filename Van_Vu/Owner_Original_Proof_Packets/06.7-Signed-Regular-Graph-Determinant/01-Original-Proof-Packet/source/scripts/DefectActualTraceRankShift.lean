import scripts.DefectActualEdgeResolventMoments
import GeneralizedBulk.Graph.RankTrace
/-! Unconditional normalized Stieltjes shift, physical switched graph.
The sharp rank two estimate needs no source-good graph or endpoint event;
all rejected proposals have exactly zero difference. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualSpectralLog
namespace Vu.DefectActualTraceRankShift
variable {N d:ℕ}
theorem accepted (s:Proposal N d) (ha:Admissible s) (η:ℝ) (hη:0<η):
    ‖signal (graphOf s) η-signal (switchedGraph s ha) η‖≤4/((N:ℝ)*η):=by
  let z:=(η:ℂ)*Complex.I
  have hz:z.im=η:=by simp [z,Complex.mul_im]
  have h:=GeneralizedBulk.Graph.norm_hermitian_resolvent_trace_sub_le
    ((graphOf s).val.adjMatrix ℂ) ((switchedGraph s ha).val.adjMatrix ℂ)
    (shifted_adjacency_hermitian _) (shifted_adjacency_hermitian _) z (hz.symm ▸ hη.ne')
  have hr:(↑((((switchedGraph s ha).val.adjMatrix ℂ)-(graphOf s).val.adjMatrix ℂ).rank):ℝ)≤2:=by
    exact_mod_cast actual_switch_rank_le_two s ha
  rw [hz,abs_of_pos hη] at h
  have hc:‖(shifted (graphOf s) η)⁻¹.trace-(shifted (switchedGraph s ha) η)⁻¹.trace‖≤4/η:=
    h.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring))
  rw [signal,signal,←sub_div,norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (by ring)
theorem actual (s:Proposal N d) (q:Proposal N d→Prop) (η:ℝ) (hη:0<η):
    ‖signal (graphOf s) η-signal (graphOf (switchEquiv N d q s)) η‖≤4/((N:ℝ)*η):=by
  change ‖signal (graphOf s) η-signal (graphOf (restrictedFlip rawFlip q s)) η‖≤_
  by_cases hq:q s ∧ q (rawFlip s)
  · rw [restrictedFlip,if_pos hq]
    by_cases ha:Admissible s
    · rw [rawFlip,dif_pos ha];exact accepted s ha η hη
    · rw [rawFlip,dif_neg ha,sub_self,norm_zero];positivity
  · rw [restrictedFlip,if_neg hq,sub_self,norm_zero];positivity
#print axioms accepted
#print axioms actual
end Vu.DefectActualTraceRankShift
