import scripts.DefectActualAtHeightFailure
import scripts.DefectActualTraceSquareTransfer
/-! The source regularity event at each height may be removed at polynomially small cost.
The resulting graphwise cutoff is height independent. -/
noncomputable section
open LocalLaw Filter Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualEdgeResolventMoments Vu.DefectActualSpectralLog
 Vu.DefectActualSimpleSwitchRatio Vu.DefectActualHYMarkedDeletion Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualSourceRescaling Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualTraceRemoveSpectralEvent
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
theorem signal_bound (G:Graph N d) (η:ℝ) (hN:0<N) (hη:0<η):‖signal G η‖≤1/η:=by
  letI:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  have he:signal G η=𝔼 i:Fin N,((shifted G η)⁻¹) i i:=by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin];rfl
  rw [he]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans
  exact (Finset.expect_le_expect (s:=Finset.univ) (fun i _=>shifted_inverse_entry_bound _ (shifted_adjacency_hermitian G) η hη i i)).trans_eq (Fintype.expect_const _)
theorem remove (R:ℕ) (P:Graph N d→Prop) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
  (𝔼 G:Graph N d,(if good R G then ‖signal G η-center d η‖^2 else 0))≤
   (𝔼 G:Graph N d,(if good R G ∧ P G then ‖signal G η-center d η‖^2 else 0))+
   (1/η+1)^2*Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>good R G ∧ ¬P G):=by
  have hh(G:Graph N d):‖signal G η-center d η‖≤1/η+1:=
    (norm_sub_le ..).trans (add_le_add (signal_bound G η hN hη) (center_norm d η hd hη))
  unfold Vu.DefectActualTwoSidedStarBudget.mass
  rw [Finset.mul_expect,←Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro G _
  by_cases h:good R G
  · by_cases j:P G
    · simp [h,j]
    · simpa [h,j] using pow_le_pow_left₀ (norm_nonneg _) (hh G) 2
  · simp [h]
theorem actual (d D:ℕ) (a b c β:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      let R:=logarithmicRadius (c/4) d N
      let l:=logarithmicRadius β d N
      let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l (sourceUniformLawConstant d) (param d η) (G:LocalLaw.RegularGraph N d)
      (𝔼 G:Graph N d,(if good R G then ‖signal G η-center d η‖^2 else 0))≤
       (𝔼 G:Graph N d,(if good R G ∧ P G then ‖signal G η-center d η‖^2 else 0))+(1/η+1)^2*(2/(N:ℝ)^D):=by
  filter_upwards [Vu.DefectActualAtHeightFailure.actual d D a b c β hd ha hb hc hc1 hβ hβc,eventually_gt_atTop 0] with N hfail hN
  intro hg η hη hheight R l P
  exact (remove R P η hN hd hη).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hfail hg η hη hheight) (sq_nonneg _)) _)
#print axioms signal_bound
#print axioms remove
#print axioms actual
end Vu.DefectActualTraceRemoveSpectralEvent
