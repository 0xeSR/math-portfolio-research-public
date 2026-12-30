import scripts.DefectActualFixedRemoteMoment
import scripts.DefectActualTransformedCovariance
/-! Identify the literal finite block derivative with its two physical
edge-row transforms (hence with the covariance computation on the
unpunctured graph). There are no entries from unrelated remote marks. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableRemoteBlocks Vu.DefectActualFixedRemoteJet
namespace Vu.DefectActualCrossRows
variable {n:ℕ} {V:Type*} [Fintype V] [DecidableEq V]
def weight (h:ℂ) (a b:Bool):ℂ:=if a=b then 1 else h
def rowTransform (h:ℂ) (i k:Bool) (K:Bool→Bool→ℂ):ℂ:=∑a,∑b,weight h i a*weight h k b*K a b
theorem tree_rows (h:ℂ):(T h:M (I n))=Vu.DefectActualVariableRemoteBlocks.diag (fun _=>weight h):=by
  ext ⟨a,i⟩ ⟨b,k⟩
  cases i <;> cases k <;> by_cases e:a=b <;> simp [T,weight,Vu.DefectActualVariableRemoteBlocks.diag,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,e]
theorem derivative (K:M (I n)) (h:ℂ) (u v:Fin n) (hu:u≠v) (i k:Bool):
    ((T h)*(K-cutBase K)*(T h):M (I n)) (u,i) (v,k)=rowTransform h i k (fun a b=>K (u,a) (v,b)):=by
  simp only [tree_rows,mixed_entry]
  unfold rowTransform
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  have hsym:weight h b k=weight h k b:=by simp only [weight,eq_comm]
  simp only [Matrix.sub_apply,cutBase,Vu.DefectActualVariableRemoteBlocks.diag,hu,if_false,sub_zero,hsym]
  ring

theorem finite_residual (H:M V) (z:ℂ) (f:I n→V) (h:ℂ) (u v:Fin n) (hu:u≠v) (i k:Bool):
    ‖green (H-edges f) z (f (u,i)) (f (v,k))-
       rowTransform h i k (fun a b=>green H z (f (u,a)) (f (v,b)))‖^2=fixedRem H z f h (u,i) (v,k):=by
  unfold fixedRem
  simp only [Matrix.sub_apply,Vu.DefectActualVariableRemoteBlocks.diag,hu,if_false,sub_zero,derivative _ h u v hu,box_entry]

theorem row_linear (h:ℂ) (i k:Bool) (A B:Bool→Bool→ℂ):
    rowTransform h i k A-rowTransform h i k B=rowTransform h i k (fun a b=>A a b-B a b):=by
  simp only [rowTransform,mul_sub,Finset.sum_sub_distrib]
theorem row_norm (h:ℂ) (hh:‖h‖≤1) (i k:Bool) (A:Bool→Bool→ℂ):
    ‖rowTransform h i k A‖^2≤4*∑a,∑b,‖A a b‖^2:=by
  have w(a b:Bool):‖weight h a b‖≤1:=by unfold weight;split <;> simp [hh]
  let L:=fun p:Bool×Bool=>weight h i p.1*weight h k p.2*A p.1 p.2
  have he:rowTransform h i k A=∑p,L p:=by simp only [L,rowTransform,Fintype.sum_prod_type]
  rw [he]
  have hl(p:Bool×Bool):‖L p‖≤‖A p.1 p.2‖:=by
    have hs:‖weight h i p.1‖*‖weight h k p.2‖≤1:=(mul_le_mul (w i _) (w k _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [L,norm_mul,one_mul] using mul_le_mul_of_nonneg_right hs (norm_nonneg (A p.1 p.2))
  have hn:‖∑p,L p‖≤∑p:Bool×Bool,‖A p.1 p.2‖:=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _=>hl p))
  have hu:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun p:Bool×Bool=>‖A p.1 p.2‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by simpa only [Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Fintype.sum_prod_type,show (2:ℝ)*2=4 by norm_num] using hu)

#print axioms derivative
#print axioms finite_residual
#print axioms row_norm
end Vu.DefectActualCrossRows
