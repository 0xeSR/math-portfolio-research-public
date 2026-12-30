import scripts.DefectActualVariableBlockJet
/-! Variable diagonal base consists of the true single-deletion resolvents,
one per marked remote edge. Its Taylor coefficient between different
groups uses *only those two groups*, not the rest of the chart. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet
namespace Vu.DefectActualVariableRemoteBlocks
variable {n:ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
def jb : M Bool:=fun a b=>if !a=b then 1 else 0
def diag (A:Fin n→M Bool):M (I n):=fun i j=>if i.1=j.1 then A i.1 i.2 j.2 else 0
def row (K:M (I n)) (u:Fin n):M Bool:=fun i j=>K (u,i) (u,j)
def cutBase (K:M (I n)):M (I n):=diag (row K)
def Rg (D:M Bool):M Bool:=1+jb*D
def Lg (D:M Bool):M Bool:=1+D*jb
theorem diag_mul (A B:Fin n→M Bool):diag A*diag B=diag (fun u=>A u*B u):=by
  ext ⟨u,a⟩ ⟨v,b⟩
  by_cases he:u=v
  · subst v
    simp [diag,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,Finset.sum_ite_eq,eq_comm]
  · simp [diag,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,he,Ne.symm he]
theorem diag_jb : (J₀:M (I n))=diag (fun _=>jb):=by
  ext ⟨u,a⟩ ⟨v,b⟩;cases a <;> cases b <;> by_cases he:u=v <;> simp [diag,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,jb,he]
theorem diag_one : (1:M (I n))=diag (fun _=>(1:M Bool)):=by
  ext ⟨u,a⟩ ⟨v,b⟩;by_cases he:u=v <;> simp [diag,Matrix.one_apply,he]
theorem diag_add (A B:Fin n→M Bool):diag A+diag B=diag (fun u=>A u+B u):=by
  ext ⟨u,a⟩ ⟨v,b⟩;by_cases he:u=v <;> simp [diag,he]
theorem block_L (A:Fin n→M Bool) : L (diag A) J₀=diag (fun u=>Lg (A u)):=by
  unfold L Lg; rw [diag_jb,diag_mul,diag_one,diag_add]
theorem block_R (A:Fin n→M Bool) : R (diag A) J₀=diag (fun u=>Rg (A u)):=by
  unfold R Rg; rw [diag_jb,diag_mul,diag_one,diag_add]
theorem mixed_entry (A B:Fin n→M Bool) (E:M (I n)) (u v:Fin n) (a b:Bool):
    (diag A*E*diag B) (u,a) (v,b)=∑i:Bool,∑j:Bool,A u a i*E (u,i) (v,j)*B v j b:=by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type_right,diag,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_mul]
  rw [Finset.sum_comm]

def chunk (K:M (I 1)):M Bool:=row K 0
theorem chunk_product (A B:M (I 1)):chunk (A*B)=chunk A*chunk B:=by
  ext a b;simp [chunk,row,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_one]
theorem chunk_j : chunk J₀=jb:=by ext a b;cases a <;> cases b <;> simp [chunk,row,Vu.DefectActualPairedEntryCap.J,jb,Vu.DefectActualPairedEntryCap.swap]
variable {V:Type*} [Fintype V] [DecidableEq V]
def oneMark (f:I n→V) (u:Fin n):I 1→V:=fun p=>f (u,p.2)
def oneCut (H:M V) (z:ℂ) (f:I n→V) (u:Fin n):M Bool:=
  chunk (box (oneMark f u) (green (H-edges (oneMark f u)) z))
theorem local_equation (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (u:Fin n):
    oneCut H z f u=row (box f (green H z)) u+row (box f (green H z)) u*jb*oneCut H z f u:=by
  have he:=congrArg chunk (actual_equation H hH z hz (oneMark f u))
  have addE(A B:M (I 1)):chunk (A+B)=chunk A+chunk B:=rfl
  have hr:chunk (box (oneMark f u) (green H z))=row (box f (green H z)) u:=by
    ext a b;simp [chunk,row,box_entry,oneMark]
  simpa only [addE,chunk_product,chunk_j,hr,oneCut] using he
theorem block_equation (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V):
    diag (oneCut H z f)=cutBase (box f (green H z))+
      cutBase (box f (green H z))*J₀*diag (oneCut H z f):=by
  unfold cutBase;rw [diag_jb,diag_mul,diag_mul,diag_add]
  exact congrArg diag (funext (local_equation H hH z hz f))
#print axioms diag_mul
#print axioms mixed_entry
#print axioms local_equation
#print axioms block_equation
end Vu.DefectActualVariableRemoteBlocks
