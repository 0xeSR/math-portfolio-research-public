import scripts.DefectActualSharpChartLoss
/-! Four specified cross bits: remove the entire geometry/acceptance
conditioning after linearizing the two physical deleted entries. The result
is truly iid on marks given the graph, while the rejection error costs
probability itself, never its square root. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualCrossProductBudget Vu.DefectActualSharpChartLoss Vu.DefectActualThreeCompletions
 Vu.DefectActualDeletedPairComparison Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualEdgeResolventMoments Vu.DefectCrossProductStability
namespace Vu.DefectActualChartFullProxy
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def phys (η:ℝ) (b x y u v:Bool) (t:Proposal N d):ℂ:=D t η x y*op b (D t η u v)
def lin (η:ℝ) (b x y u v:Bool) (t:Proposal N d):ℂ:=L t η x y*op b (L t η u v)
theorem guarded (η a C γ M T:ℝ) (R l:ℕ) (hN:0<N) (hd:3≤d) (hη:0<η) (hM:0≤M) (hT:0≤T) (hG:Nonempty (Graph N d))
   (b x y u v:Bool) (F:Graph N d→ℂ) (hF:∀G,‖F G‖≤1):
  let r:=radius d γ η;let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P
  r≤l→4*l+1≤R→0≤E→E≤1→8*(Fintype.card (Vu.DefectActualPairedEntryCap.I 2):ℝ)*E≤1 →
  (∀G:Graph N d,Ω R P G→(signal G η).im≤T)→(∀t:Proposal N d,Ω R P (graphOf t)→‖lin η b x y u v t‖≤M)→
  ‖masked (guard q) (fun t=>F (graphOf t)*phys η b x y u v t)-masked (fun t=>Ω R P (graphOf t)) (fun t=>F (graphOf t)*lin η b x y u v t)‖≤
    (K*E)*(8*(T/((N:ℝ)*η)))+M*β₀ R γ η P:=by
  intro r P E q hr hR hE h1 hs hb hm
  let f:=fun t:Proposal N d=>F (graphOf t)*phys η b x y u v t
  let g:=fun t:Proposal N d=>F (graphOf t)*lin η b x y u v t
  let p:=fun t:Proposal N d=>Ω R P (graphOf t)
  have hK:0≤K:=by unfold K;positivity
  have hur:=Vu.DefectActualClippedChartGuards.actual false R γ η M hN (by omega) P g hM
    (fun t h=>by dsimp only [g];rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (hm t h))
  have h₂:‖masked (guard q) g-masked p g‖≤M*β₀ R γ η P:=by rw [norm_sub_rev];exact hur
  have h₁:‖masked (guard q) f-masked (guard q) g‖≤(K*E)*(8*(T/((N:ℝ)*η))):=by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sphere η T R P (by omega) hη hT hG hb) (mul_nonneg hK hE))
    unfold masked;rw [←Finset.expect_sub_distrib,Finset.mul_expect];apply (RCLike.norm_expect_le (K:=ℝ)).trans
    apply Finset.expect_le_expect;intro t _
    by_cases h:guard q t
    · have hΩ:Ω R P (graphOf t):=⟨h.2.1.1,h.2.1.2.1⟩
      simp only [if_pos h,if_pos hΩ,f,g,←mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (point t hd η a C hη r l R hr hR b x y u v hE h1 hs h)
    · simp only [if_neg h,sub_self,norm_zero];split
      · exact mul_nonneg (mul_nonneg hK hE) (s_nonneg t η)
      · simp
  have hh:=dist_triangle (masked (guard q) f) (masked (guard q) g) (masked p g);simp only [dist_eq_norm] at hh
  exact hh.trans (add_le_add h₁ h₂)
#print axioms guarded
end Vu.DefectActualChartFullProxy
