import scripts.DefectActualChartLogCap
import scripts.DefectActualThreeCompletions
import scripts.DefectActualSwitchTransportODE
/-! Changing a marked completion changes the original determinant phase only by
the normalized spectral scale times the actual finite local error. Works for
either alternate completion and for an arbitrary complex test of the deleted graph. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison Vu.DefectActualThreeCompletions
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectActualOrdinaryRejection
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
namespace Vu.DefectActualChartPhaseTransport
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem phase_lip (c x y:ℝ):‖phase c y-phase c x‖≤|c| * |y-x|:=by
  have hh(t:ℝ):HasDerivAt (phase c) ((c:ℂ)*Complex.I*phase c t) t:=by
    have hw:=Vu.DefectSpectralLogDeriv.phase_deriv id 1 t ((c:ℂ)*Complex.I) (hasDerivAt_id t)
    convert hw using 1
    · funext t;unfold phase;simp only [id_eq,Complex.ofReal_mul];ring_nf
    · unfold phase;simp only [id_eq,Complex.ofReal_one,mul_one,Complex.ofReal_mul];ring_nf
  rw [←Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ) (𝕜:=ℝ) (fun t _=>(hh t).differentiableAt) _ convex_univ (Set.mem_univ _) (Set.mem_univ _)
  intro t _;rw [(hh t).deriv,norm_mul,norm_mul,phase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs];simp
theorem chart_graph (b:Bool) (s:Proposal N d):graphOf (chart b s)=graphOf s:=by cases b <;> rfl
theorem point (s:Proposal N d) (b:Bool) (hd:3≤d) (η a C c:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η))
    0≤E→E≤1→active b (admiss R r P) s→
    ‖phase c (centeredX η (graphOf (τ b s)))-phase c (centeredX η (graphOf s))‖≤|c| *(168*E):=by
  intro P E hE hE1 hact
  let q:=admiss R r P
  let w:=chart b s
  have hw:guard q w:=hact
  have hsw:switchEquiv N d q w=rawFlip w:=by change restrictedFlip rawFlip q w=rawFlip w;simp [restrictedFlip,hw.2]
  have hG:graphOf (τ b s)=graphOf (switchEquiv N d q w):=by rw [transform,chart_graph,hsw]
  have hx:=Vu.DefectActualChartLogCap.log_cap w hd η a C hη r l R hr hR hE hE1
  apply (phase_lip ..).trans;apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold centeredX;rw [sub_sub_sub_cancel_right,hG,←chart_graph b s];exact hx
theorem weighted (s:Type*) [Fintype s] (p:s→Prop) (F G X:s→ℂ) (K:ℝ) (h:∀i,p i→‖F i-G i‖≤K):
  ‖(𝔼 i:s,(if p i then F i*X i else 0))-(𝔼 i:s,(if p i then G i*X i else 0))‖≤
    K*(𝔼 i:s,(if p i then ‖X i‖ else 0)):=by
  rw [←Finset.expect_sub_distrib,Finset.mul_expect]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro i _
  by_cases hi:p i
  · simp only [if_pos hi,←sub_mul,norm_mul];exact mul_le_mul_of_nonneg_right (h i hi) (norm_nonneg _)
  · simp [hi]
#print axioms phase_lip
#print axioms point
#print axioms weighted
end Vu.DefectActualChartPhaseTransport
