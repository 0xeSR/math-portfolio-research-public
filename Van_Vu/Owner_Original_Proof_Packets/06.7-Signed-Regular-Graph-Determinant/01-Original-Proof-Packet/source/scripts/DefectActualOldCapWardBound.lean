import scripts.DefectActualOldOnlyWard
/-! Actual sharp conditional Ward estimate for the within-old-deleted
resolvent entry given *only* old, regular graph data. -/
noncomputable section
set_option maxHeartbeats 900000
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualOldOnlyWard Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion
  Vu.DefectActualDeletedWardGain Vu.DefectActualFourTerminalFactor Vu.DefectActualDeletedPairComparison
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross Vu.DefectActualSimpleSwitchRatio
  Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualOldCapWardBound
variable {N d : ℕ}
def oldClose (s : Proposal N d) (η : ℝ) (m h : ℂ):Prop:=
  ∀ i j,‖(shifted (graphOf s) η)⁻¹ (v₂ s i) (v₂ s j)-K₀ m h i j‖≤1/16

theorem d₁_bound (s : Proposal N d) (η : ℝ) (hη : 0<η) (m h : ℂ)
    (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m) (he : oldClose s η m h)
    (i j : Fin 2):‖D₁ s η i j‖≤32:=by
  let tag:=fun i : Fin 2=>decide (i≠0)
  have hw:=actual_cut_cap (graphOf s) (v₁ s) η hη m h (by decide) hh hm ht
    (old_one s η m h he) (0,tag i) (0,tag j)
  fin_cases i <;> fin_cases j <;> simpa [D₁,P,blk_entry,pos,tag,v₁] using hw

theorem d₂_bound (s : Proposal N d) (hs : Admissible s) (η : ℝ) (hη : 0<η) (m h : ℂ)
    (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m) (he : oldClose s η m h)
    (i j : Fin 2):‖D₂ s η i j‖≤32:=by
  let tag:=fun i : Fin 2=>decide (i≠0)
  have hw:=actual_cut_cap (graphOf s) (v₂ s) η hη m h (by decide) hh hm ht
    he (1,tag i) (1,tag j)
  fin_cases i <;> fin_cases j <;> simpa [D₂,Q,blk_entry,pos,tag,v₂,deleted_double s hs] using hw

theorem swap_right_left_bounds (A : B2) (hA : ∀ i j,‖A i j‖≤32) (i j : Fin 2):
    ‖(1+A*J₂ : B2) i j‖≤33 ∧ ‖(1+J₂*A : B2) i j‖≤33:=by
  have hx : ‖(1:B2) i j‖≤1:=by by_cases he:i=j <;> simp [Matrix.one_apply,he]
  have hr : ‖(A*J₂) i j‖≤32:=by
    fin_cases j
    · simpa [J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fin.sum_univ_two] using hA i 1
    · simpa [J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fin.sum_univ_two] using hA i 0
  have hl : ‖(J₂*A) i j‖≤32:=by
    fin_cases i
    · simpa [J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fin.sum_univ_two] using hA 1 j
    · simpa [J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fin.sum_univ_two] using hA 0 j
  constructor
  · rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hx hr).trans_eq (by norm_num))
  · rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hx hl).trans_eq (by norm_num))

theorem actual_old_only_ward (η : ℝ) (hη : 0<η) (hd : 0<d) (m h : ℂ)
    (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m)
    (q : Proposal N d→Prop) (p : RegularGraph N d→Prop)
    (hp : ∀s,guard q s → p (graphOf s))
    (hOld : ∀s,guard q s → oldClose s η m h):
    (𝔼 s : Proposal N d,if guard q s then ‖deletedGreen η (deleted s) (a s) (b s)‖^2 else 0)≤
      16*(33:ℝ)^4*(𝔼 g : RegularGraph N d,if p g then (signal g η).im/((N:ℝ)*η) else 0):=by
  apply actual_full_ward η 33 hη (by norm_num) hd q p hp
  intro s hs
  obtain ⟨hu,hinv⟩:=single_inverse s η hη
  refine ⟨hu,fun i=>?_,fun j=>?_⟩
  · rw [hinv]
    exact (swap_right_left_bounds _ (d₁_bound s η hη m h hm hh ht (hOld s hs)) 0 i).1
  · exact (swap_right_left_bounds _ (d₂_bound s hs.1 η hη m h hm hh ht (hOld s hs)) j 1).2
#print axioms d₁_bound
#print axioms d₂_bound
#print axioms actual_old_only_ward
end Vu.DefectActualOldCapWardBound
