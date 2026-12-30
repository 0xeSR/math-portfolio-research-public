import scripts.DefectActualNeighborLegWard
/-! Restoring the other root of the two-star cavity. First delete the
observed root(s) T and fix the two marked old neighbors x,y. Average
the other originally uniform root, after any common event is imposed.
The finite Ward gain comes from the original unconditioned vertex sum. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualRemoteRemainderMoment Vu.DefectActualSpectralLog
namespace Vu.DefectActualRestoreRootWard
variable {V:Type*} [Fintype V] [DecidableEq V] {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem singleton_correction (H:M V) (z:ℂ) (w x y:V):
    principalSchurCorrection H ({w}:Set V) z x y=green H z x w*(green H z w w)⁻¹*green H z w y:=by
  let w₀:({w}:Set V):=⟨w,rfl⟩
  simp only [principalSchurCorrection,Matrix.mul_apply]
  rw [Finset.sum_eq_single w₀]
  · rw [Finset.sum_eq_single w₀]
    · simp only [Matrix.inv_subsingleton,Matrix.diagonal_apply_eq,Matrix.submatrix_apply,id_eq,Ring.inverse_eq_inv,w₀]
    · intro a _ h;exact False.elim (h (Subsingleton.elim _ _))
    · intro h;exact False.elim (h (@Finset.mem_univ _ (@Subtype.fintype V (fun x=>x∈({w}:Set V)) (fun _=>Classical.propDecidable _) inferInstance) w₀))
  · intro a _ h;exact False.elim (h (Subsingleton.elim _ _))
  · intro h;exact False.elim (h (@Finset.mem_univ _ (@Subtype.fintype V (fun x=>x∈({w}:Set V)) (fun _=>Classical.propDecidable _) inferInstance) w₀))
theorem individual (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (w x y:V) (δ B:ℝ)
    (hleft:‖green H z x w‖≤δ) (hb:‖(green H z w w)⁻¹‖≤B):
    ‖green H z x y-maskedDeletedGreen H ({w}:Set V) z x y‖^2≤(δ*B)^2*‖green H z w y‖^2:=by
  have he:=maskedDeletedGreen_difference_bound H hH ({w}:Set V) z hz x y
  rw [singleton_correction,norm_mul,norm_mul] at he
  have hδ:0≤δ:=(norm_nonneg _).trans hleft
  have hl:=mul_le_mul hleft hb (norm_nonneg _) hδ
  have hw:=pow_le_pow_left₀ (norm_nonneg _) (he.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) 2
  simpa only [mul_pow] using hw

def score (G:Graph N d) (T:Set (Fin N)) (z:ℂ) (x y:(Tᶜ:Set (Fin N))) (P:Fin N→Prop) (u:Fin N):ℝ:=
  if hu:u∉T then if P u then let w:(Tᶜ:Set (Fin N)):=⟨u,hu⟩
    ‖green (principal G T) z x y-maskedDeletedGreen (principal G T) ({w}:Set _) z x y‖^2 else 0 else 0

theorem actual (G:Graph N d) (T:Set (Fin N)) (z:ℂ) (hz:0<z.im) (x y:(Tᶜ:Set (Fin N))) (P:Fin N→Prop)
    (δ B:ℝ) (he:∀w:(Tᶜ:Set (Fin N)),P w.val→‖green (principal G T) z x w‖≤δ ∧ ‖(green (principal G T) z w w)⁻¹‖≤B):
    (𝔼 u:Fin N,score G T z x y P u)≤(δ*B)^2*((green (principal G T) z y y).im/z.im/(N:ℝ)):=by
  let H:=principal G T
  have hH:H.IsHermitian:=(shifted_adjacency_hermitian G).submatrix _
  let L:=Vu.DefectActualNeighborLegWard.keptLeg G T z y
  have pt(u:Fin N):score G T z x y P u≤(δ*B)^2*L u:=by
    by_cases hu:u∉T
    · let w:(Tᶜ:Set (Fin N)):=⟨u,hu⟩
      by_cases hp:P u
      · simp only [score,dif_pos hu,if_pos hp,L,Vu.DefectActualNeighborLegWard.keptLeg]
        exact individual H hH z hz w x y δ B (he w hp).1 (he w hp).2
      · simp only [score,dif_pos hu,if_neg hp,L,Vu.DefectActualNeighborLegWard.keptLeg];positivity
    · simp only [score,dif_neg hu,L,Vu.DefectActualNeighborLegWard.keptLeg,mul_zero,le_refl]
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun u _=>pt u)
  rw [←Finset.mul_expect] at hw
  have hsum:(∑u:Fin N,L u)=∑w:(Tᶜ:Set (Fin N)),‖green H z w y‖^2:=by
    rw [←Fintype.sum_subtype_add_sum_subtype (fun u:Fin N=>u∉T) L]
    have h0:(∑w:{u:Fin N//¬u∉T},L w.val)=0:=by
      apply Finset.sum_eq_zero;intro w _;simp only [L,Vu.DefectActualNeighborLegWard.keptLeg,dif_neg w.property]
    rw [h0,add_zero];apply Finset.sum_congr rfl;intro w _
    simp only [L,Vu.DefectActualNeighborLegWard.keptLeg,dif_pos w.property,H];rfl
  have hmean:(𝔼 u:Fin N,L u)=(green H z y y).im/z.im/(N:ℝ):=by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,hsum,ward_identity_column H hH z hz y]
  rwa [hmean] at hw
#print axioms singleton_correction
#print axioms individual
#print axioms actual
end Vu.DefectActualRestoreRootWard
