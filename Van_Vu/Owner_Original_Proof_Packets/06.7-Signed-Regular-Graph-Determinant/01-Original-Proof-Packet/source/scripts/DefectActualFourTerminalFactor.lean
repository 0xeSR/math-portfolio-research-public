import scripts.DefectActualDeletedPairComparison
import scripts.DefectActualCavityJet
/-! Exact sharp cross transmission through two deleted edges: unlike a
generic Taylor estimate the entire discrepancy contains the actual old
cross block as a factor. -/
noncomputable section
open Matrix
open scoped BigOperators Classical Matrix.L2OpNorm
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison
  Vu.DefectActualSpectralLog Vu.DefectActualSimpleSwitchRatio
namespace Vu.DefectActualFourTerminalFactor
abbrev Two:=Fin 2
abbrev B2:=Matrix Two Two ℂ
def J : B2:=fun i j=>if i=j then 0 else 1
def selector {V : Type*} [DecidableEq V] (a b : V) : Matrix V Two ℂ :=
  fun i j=>if i=(if j=0 then a else b) then 1 else 0

theorem select_edge {V : Type*} [DecidableEq V] (a b : V) (hab : a≠b) (i j : V) :
    (selector a b * J * (selector a b).transpose) i j=
        if (SimpleGraph.edge a b).Adj i j then 1 else 0 := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,selector,J,SimpleGraph.edge_adj]
  by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : j=a <;> by_cases he : j=b <;>
    simp_all

variable {N d : ℕ}
theorem deleted_adj (s : Proposal N d) (h : Admissible s) :
   (deleted s).adjMatrix ℂ=(graphOf s).val.adjMatrix ℂ-
     (selector (a s) (b s)*J*(selector (a s) (b s)).transpose+
      selector (c s) (e s)*J*(selector (c s) (e s)).transpose) := by
  ext i j
  rw [Matrix.sub_apply,Matrix.add_apply,select_edge _ _ h.ab_ne,select_edge _ _ h.cd_ne]
  simp only [deleted,SimpleGraph.adjMatrix_apply,SimpleGraph.sdiff_adj,LocalLaw.switchingRemoved,
    SimpleGraph.sup_adj]
  have hab : (SimpleGraph.edge (a s) (b s))≤(graphOf s).val:=le_trans le_sup_left h.removed_le
  have hce : (SimpleGraph.edge (c s) (e s))≤(graphOf s).val:=le_trans le_sup_right h.removed_le
  by_cases h1 : (SimpleGraph.edge (a s) (b s)).Adj i j
  · have hn : ¬(SimpleGraph.edge (c s) (e s)).Adj i j := by
      intro h2
      obtain ⟨h1',_⟩:=(SimpleGraph.edge_adj _ _ _ _).mp h1
      obtain ⟨h2',_⟩:=(SimpleGraph.edge_adj _ _ _ _).mp h2
      rcases h1' with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rcases h2' with ⟨hi',hj'⟩|⟨hi',hj'⟩ <;>
        first | exact h.ac_ne (hi.symm.trans hi') | exact h.ad_ne (hi.symm.trans hi') | exact h.bc_ne (hi.symm.trans hi') | exact h.bd_ne (hi.symm.trans hi')
    simp [h1,hn,hab h1]
  · by_cases h2 : (SimpleGraph.edge (c s) (e s)).Adj i j
    · simp [h1,h2,hce h2]
    · simp [h1,h2]

def blk {V : Type*} [Fintype V] (P : Matrix V Two ℂ) (K : Matrix V V ℂ)
    (Q : Matrix V Two ℂ) : B2 := P.transpose*K*Q

theorem projected {V : Type*} [Fintype V] (K D : Matrix V V ℂ)
    (P Q : Matrix V Two ℂ)
    (h : D=K+K*(P*J*P.transpose+Q*J*Q.transpose)*D) :
    blk P D Q=blk P K Q + blk P K P*J*blk P D Q + blk P K Q*J*blk Q D Q := by
  have hc:=congrArg (fun X : Matrix V V ℂ=>P.transpose*X*Q) h
  simpa only [blk,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,add_assoc] using hc

theorem cross_factor (X Y A B L : B2) (hh : Y=X+A*J*Y+X*J*B)
    (hL : L*(1-A*J)=1) : Y=L*X*(1+J*B) := by
  have h : (1-A*J)*Y=X*(1+J*B) := by
    calc _=Y-A*J*Y := by noncomm_ring
         _=(X+A*J*Y+X*J*B)-A*J*Y := by nth_rw 1 [hh]
         _=_ := by noncomm_ring
  have hw:=congrArg (fun M:B2=>L*M) h
  simpa only [←Matrix.mul_assoc,hL,Matrix.one_mul] using hw

theorem actual_cross_factor (s : Proposal N d) (h : Admissible s) (η : ℝ) (hη : 0<η) :
  let P:=selector (a s) (b s); let Q:=selector (c s) (e s)
  let K:=(shifted (graphOf s) η)⁻¹; let D:=deletedGreen η (deleted s)
  let A:=blk P K P; let B:=blk Q D Q
  IsUnit (1-A*J) → blk P D Q=(1-A*J)⁻¹*blk P K Q*(1+J*B) := by
  dsimp only
  intro hL
  let P:=selector (a s) (b s)
  let Q:=selector (c s) (e s)
  let S:=shifted (graphOf s) η
  let T:=P*J*P.transpose+Q*J*Q.transpose
  have hn := shifted_det_nonzero (graphOf s) η hη
  have hD : (deleted s).adjMatrix ℂ - ((η:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ)=S-T := by
    rw [deleted_adj s h]
    unfold S T P Q shifted
    abel
  have hh : ((deleted s).adjMatrix ℂ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,SimpleGraph.adjMatrix_apply]
    rw [(deleted s).adj_comm j i]
    split_ifs <;> simp
  have hhdet : (S-T).det≠0 := by
    rw [←hD,shifted_det_eq_prod _ hh]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>shifted_eigenvalue_nonzero _ η hη)
  have hr := Vu.CompressedGreenUpdate.resolvent_left_explicit S (-T) S⁻¹ (S-T)⁻¹
    (Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hn))
    (by rw [←sub_eq_add_neg];exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hhdet))
  rw [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add] at hr
  have hc:=projected S⁻¹ (S-T)⁻¹ P Q hr
  unfold deletedGreen
  rw [hD]
  exact cross_factor _ _ _ _ _ hc (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL))

#print axioms actual_cross_factor
end Vu.DefectActualFourTerminalFactor
