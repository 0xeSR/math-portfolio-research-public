import scripts.DefectActualOneEdgeGluing
import scripts.DefectActualOldCapWardBound
/-! The diagonal-cavity proof needs the Green entry across a *single*
missing edge, not merely a four-terminal deletion. This is the restoration
step with an explicit common-event bound on the true simple-graph law. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualOneEdgeGluing Vu.DefectActualOldCapWardBound Vu.DefectActualOldOnlyWard
  Vu.DefectActualDeletedWardGain Vu.DefectActualFourTerminalFactor Vu.DefectActualDeletedPairComparison
  Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint Vu.DefectActualPairedCompletion
  Vu.DefectActualWeightedCross Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
  Vu.DefectActualEdgeWard Vu.DefectOrientedCovariance Vu.DefectActualOrdinaryBoundaryFlux
namespace Vu.DefectActualSingleEdgeWard
variable {N d : ℕ}

theorem W_bound (s : Proposal N d) (η : ℝ) (hη : 0<η) (m h : ℂ)
    (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m) (he : oldClose s η m h) (i j : Fin 2):
    ‖W s η i j‖≤32:=by
  let tag:=fun i : Fin 2=>decide (i≠0)
  have hw:=actual_cut_cap (graphOf s) (v₂ s) η hη m h (by decide) hh hm ht
    he (1,tag i) (0,tag j)
  fin_cases i <;> fin_cases j <;> simpa [W,Q,P,blk_entry,pos,tag,v₂,twice,raw] using hw

theorem differential_bound (s : Proposal N d) (hs : Admissible s) (η : ℝ) (hη : 0<η)
    (m h : ℂ) (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m) (he : oldClose s η m h):
    ‖D₁ s η 0 1‖^2 ≤ 2*‖deletedGreen η (deleted s) (a s) (b s)‖^2+
      8*(33:ℝ)^4*(∑ i,∑ j,‖X s η i j‖^2) := by
  have hb:=single_difference s η hη
  have hL(i:Fin 2) : ‖(L s η)⁻¹ 0 i‖≤33:=by
    rw [(single_inverse s η hη).2]
    exact (swap_right_left_bounds _ (d₁_bound s η hη m h hm hh ht he) 0 i).1
  have hR(j:Fin 2) : ‖(J₂*W s η) j 1‖≤33:=by
    fin_cases j
    · simpa [J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fin.sum_univ_two]
        using (W_bound s η hη m h hm hh ht he 1 1).trans (by norm_num : (32:ℝ)≤33)
    · simpa [J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fin.sum_univ_two]
        using (W_bound s η hη m h hm hh ht he 0 1).trans (by norm_num : (32:ℝ)≤33)
  have hw:=compressed_entry (L s η)⁻¹ (X s η) (J₂*W s η) 0 1 33 (by norm_num) hL hR
  have heq:=congrArg (fun A:B2=>A 0 1) hb
  change D₁ s η 0 1-V s η 0 1= -(((L s η)⁻¹*X s η*(J₂*W s η)) 0 1) at heq
  have hdiff : ‖D₁ s η 0 1-V s η 0 1‖^2≤4*(33:ℝ)^4*(∑ i,∑ j,‖X s η i j‖^2) :=by rw [heq,norm_neg];exact hw
  have hc : V s η 0 1=deletedGreen η (deleted s) (a s) (b s):=by
    rw [deleted_double s hs η];simp [V,twice,raw,P,blk_entry,pos]
  rw [←hc]
  have htriangle:=norm_add_le (D₁ s η 0 1 - V s η 0 1) (V s η 0 1)
  rw [sub_add_cancel] at htriangle
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  nlinarith only [hsq,hdiff,sq_nonneg (‖D₁ s η 0 1 - V s η 0 1‖-‖V s η 0 1‖)]

theorem cross_sum (η : ℝ) (hη : 0<η) (hd : 0<d) (p : RegularGraph N d→Prop):
    (𝔼 s : Proposal N d,if p (graphOf s) then ∑ i,∑ k,‖X s η i k‖^2 else 0)=
      4*(𝔼 g : RegularGraph N d,if p g then (signal g η).im/((N:ℝ)*η) else 0):=by
  rw [proposal_real,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro g _
  have hw (i k : Fin 2) : (𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,
      ‖(X ((proposalEquiv N d).symm ⟨g,l,r⟩) η) i k‖^2)=(signal g η).im/((N:ℝ)*η) := by
    let tag:=fun n : Fin 2=>decide (n≠0)
    have wh:=actual_cross_ward g hd η hη (tag i) (tag k)
    simp only [X,blk_entry,Complex.sq_norm]
    change (𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,Complex.normSq
      ((shifted g η)⁻¹ (pos l.1 l.2.val i) (pos r.1 r.2.val k)))=_
    have hpos (u v : Fin N) (n : Fin 2) : pos u v n=endpoint (tag n) u v:=by
      by_cases he : n=0 <;> simp [pos,tag,endpoint,he]
    simpa only [hpos] using wh
  by_cases h : p g
  · change (𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,if p g then
      ∑ i,∑ k,‖X ((proposalEquiv N d).symm ⟨g,l,r⟩) η i k‖^2 else 0)=_
    simp only [if_pos h,Fin.sum_univ_two,Finset.expect_add_distrib,hw]
    ring
  · simp [graphOf,proposalEquiv,h]

theorem actual_single_guarded_ward (η : ℝ) (hη : 0<η) (hd : 0<d) (m h : ℂ)
    (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m)
    (q : Proposal N d→Prop) (p : RegularGraph N d→Prop)
    (hp : ∀s,guard q s → p (graphOf s)) (hOld : ∀s,guard q s → oldClose s η m h):
    (𝔼 s : Proposal N d,if guard q s then ‖D₁ s η 0 1‖^2 else 0)≤
      64*(33:ℝ)^4*(𝔼 g : RegularGraph N d,if p g then (signal g η).im/((N:ℝ)*η) else 0):=by
  let A:=fun s : Proposal N d=>if guard q s then ‖deletedGreen η (deleted s) (a s) (b s)‖^2 else 0
  let B:=fun s : Proposal N d=>if p (graphOf s) then ∑ i,∑ j,‖X s η i j‖^2 else 0
  have hy (s : Proposal N d) : (if guard q s then ‖D₁ s η 0 1‖^2 else 0)≤2*A s+8*(33:ℝ)^4*B s:=by
    by_cases hs:guard q s
    · simpa only [A,B,if_pos hs,if_pos (hp s hs)] using
        differential_bound s hs.1 η hη m h hm hh ht (hOld s hs)
    · simp only [A,B,if_neg hs,mul_zero,zero_add];split <;> positivity
  refine (Finset.expect_le_expect (fun s _=>hy s)).trans ?_
  simp only [Finset.expect_add_distrib,←Finset.mul_expect]
  have ha:=actual_old_only_ward η hη hd m h hm hh ht q p hp hOld
  have hb:=cross_sum η hη hd p
  dsimp only [A,B]
  rw [hb]
  linarith
#print axioms differential_bound
#print axioms actual_single_guarded_ward
end Vu.DefectActualSingleEdgeWard
