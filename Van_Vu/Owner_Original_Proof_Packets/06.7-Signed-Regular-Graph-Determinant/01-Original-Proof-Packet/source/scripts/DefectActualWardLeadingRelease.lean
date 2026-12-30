import scripts.DefectActualWardCenterWindow
import scripts.DefectActualAtHeightFailure
import scripts.DefectActualClippedChartGuards
/-! On the unique singular support the spectral cutoff may be removed
and the actual graph trace replaced by the deterministic tree trace;
only the height-independent geometric graph mask remains in the phase. -/
noncomputable section
open LocalLaw Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualHYMarkedDeletion Vu.DefectActualEdgeResolventMoments Vu.DefectActualTreeCavityNormalization Vu.DefectActualOldMarkedCavity
 Vu.DefectActualBicyclicFlux Vu.DefectUniformGraphEndpoint Vu.DefectActualWardCenterWindow
 Vu.DefectActualClippedChartGuards Vu.DefectActualTwoSidedStarBudget
namespace Vu.DefectActualWardLeadingRelease
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def weight (N d R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ) (η:ℝ):ℂ:=
    𝔼 G:Graph N d,if good R G ∧ P G then F G*((signal G η).im:ℂ) else 0
def tree (N d R:ℕ) (F:Graph N d→ℂ) (η:ℝ):ℂ:=
   (𝔼 G:Graph N d,if good R G then F G else 0)*((center d η).im:ℂ)
theorem finite (N d R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η)
   (hl:1≤Real.log (N:ℝ)) (hv:etaLower N 401≤η) (hG:Nonempty (Graph N d)) (hF:∀G,‖F G‖≤1):
   ‖weight N d R P F η-tree N d R F η‖/η≤ledger N d R η+mass (fun G:Graph N d=>good R G ∧ ¬P G)/η:=by
  let m:ℂ:=((center d η).im:ℂ)
  let f:=fun G:Graph N d=>F G*m
  let A:=weight N d R P F η;let B:=masked (fun G=>good R G ∧ P G) f;let C:=tree N d R F η
  have hnorm:‖m‖≤1:=(by simpa only [m,Complex.norm_real,Real.norm_eq_abs] using (Complex.abs_im_le_norm (center d η)).trans (center_norm d η hd hη))
  have hA:A-B=𝔼 G:Graph N d,if good R G ∧ P G then F G*(((signal G η).im-(center d η).im:ℝ):ℂ) else 0:=by
    unfold A B weight masked;rw [←Finset.expect_sub_distrib];apply Finset.expect_congr rfl;intro G _;by_cases h:good R G ∧ P G
    · simp only [if_pos h,f,m,Complex.ofReal_sub,mul_sub]
    · simp only [if_neg h,sub_zero]
  have hB:B-C= -((𝔼 G:Graph N d,if good R G ∧ ¬P G then f G else 0)):=by
    unfold B C masked tree;rw [Finset.expect_mul,←Finset.expect_sub_distrib,←Finset.expect_neg_distrib]
    apply Finset.expect_congr rfl;intro G _
    by_cases h:good R G <;> by_cases p:P G <;> simp [h,p,f,m]
  have hM:‖B-C‖ ≤ mass (fun G:Graph N d=>good R G ∧ ¬P G):=by
    rw [hB,norm_neg];apply (RCLike.norm_expect_le (K:=ℝ)).trans;unfold mass
    apply Finset.expect_le_expect;intro G _
    split <;> rename_i h
    · simp only [if_pos h,f,norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hF G)).trans hnorm
    · simp only [if_neg h,norm_zero,le_refl]
  have ht:=dist_triangle A B C;simp only [dist_eq_norm] at ht
  apply (div_le_div_of_nonneg_right ht hη.le).trans;rw [add_div,hA]
  exact add_le_add (point N d R η hN hl hv hG P F hF) (div_le_div_of_nonneg_right hM hη.le)
#print axioms finite
end Vu.DefectActualWardLeadingRelease
