import SmartNetworkAllImages
open Lean.Grind SmartTight SmartNetwork
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace SmartNetworkDirichletMatrix
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

def unit {n:Nat}(j:Fin n):Vec (K:=K) n:=fun i=>if i=j then 1 else 0

theorem unit_head {n:Nat}:unit (K:=K) (0:Fin (n+1))=head := by
  funext i;unfold unit head
  by_cases h:i.val=0
  · have he:i=0:=Fin.ext h;simp [h,he]
  · have he:i≠0:=fun e=>h (congrArg Fin.val e)
    simp [h,he]

theorem unit_lift {n:Nat}(j:Fin n):unit (K:=K) (⟨j.val+1,by omega⟩:Fin (n+1))=lift (unit j) := by
  funext i
  unfold unit lift
  by_cases h:i.val=0
  · have he:i≠(⟨j.val+1,by omega⟩:Fin (n+1)):=by intro he;have hh:=congrArg Fin.val he;change i.val=j.val+1 at hh;omega
    simp [h,he]
  · have he:i=(⟨j.val+1,by omega⟩:Fin (n+1))↔(⟨i.val-1,by omega⟩:Fin n)=j:=by
      constructor
      · intro e;apply Fin.ext;have hh:=congrArg Fin.val e;change i.val=j.val+1 at hh;change i.val-1=j.val;omega
      · intro e;apply Fin.ext;have hh:=congrArg Fin.val e;change i.val-1=j.val at hh;change i.val=j.val+1;omega
    simp [h,he]

def tailLinear {n:Nat}(L:LinearF (K:=K) (n+1)):LinearF (K:=K) n where
  F x:=L.F (lift x)
  add x y:=by rw [lift_add,L.add]
  scale a x:=by rw [lift_scale,L.scale]

theorem linear_coordinates {n:Nat}(L:LinearF (K:=K) n)(x:Vec (K:=K) n):
    L.F x=sumV (fun j=>x j*L.F (unit j)) := by
  induction n with
  | zero=>
    have h:=L.scale 0 x
    have he:(fun i=>(0:K)*x i)=x:=by funext i;exact Fin.elim0 i
    rw [he] at h
    change L.F x=0
    grind
  | succ n ih=>
    have hx:=head_tail x
    have h:=L.add (fun i=>x 0*head i) (lift (tail x))
    rw [hx,L.scale] at h
    rw [h,sumV,unit_head]
    have htail:=ih (tailLinear L) (tail x)
    change L.F (lift (tail x))=sumV (fun j=>x ⟨j.val+1,by omega⟩*L.F (lift (unit j))) at htail
    rw [htail]
    congr 1
    apply congrArg (fun f:Fin n→K=>sumV f)
    funext i
    rw [unit_lift]

def bilLinear {n:Nat}(A:SPD (K:=K) n)(x:Vec (K:=K) n):LinearF (K:=K) n where
  F y:=A.B x y
  add y z:=by rw [A.symm x,A.add,A.symm y x,A.symm z x]
  scale a y:=by rw [A.symm x,A.scale,A.symm y x]

def Mat (n:Nat):Type:=Fin n→Fin n→K
def matrixOf {n:Nat}(A:SPD (K:=K) n):Mat (K:=K) n:=fun i j=>A.B (unit i) (unit j)
def matProduct {n:Nat}(A B:Mat (K:=K) n):Mat (K:=K) n:=
  fun i j=>sumV (fun k=>A i k*B k j)
def identity {n:Nat}:Mat (K:=K) n:=fun i j=>unit i j

theorem matrixOf_action {n:Nat}(A:SPD (K:=K) n)(x:Vec (K:=K) n)(i:Fin n):
    sumV (fun j=>matrixOf A i j*x j)=A.B (unit i) x := by
  have h:=linear_coordinates (bilLinear A (unit i)) x
  change A.B (unit i) x=sumV (fun j=>x j*A.B (unit i) (unit j)) at h
  rw [h]
  congr 1
  funext j
  unfold matrixOf;grind

noncomputable def col {n:Nat}(A:SPD (K:=K) n)(j:Fin n):Vec (K:=K) n:=
  Classical.choose (spd_solve A (evalF j))

theorem col_spec {n:Nat}(A:SPD (K:=K) n)(j:Fin n)(v:Vec (K:=K) n):
    A.B (col A j) v=v j :=
  Classical.choose_spec (spd_solve A (evalF j)) v

noncomputable def matrixInverse {n:Nat}(A:SPD (K:=K) n):Mat (K:=K) n:=fun i j=>col A j i

theorem matrixInverse_symm {n:Nat}(A:SPD (K:=K) n)(i j:Fin n):
    matrixInverse A i j=matrixInverse A j i := by
  have h:=A.symm (col A i) (col A j)
  rw [col_spec,col_spec] at h
  exact h

theorem matrixOf_symm {n:Nat}(A:SPD (K:=K) n)(i j:Fin n):matrixOf A i j=matrixOf A j i:=A.symm _ _

theorem matrixInverse_right {n:Nat}(A:SPD (K:=K) n):
    matProduct (matrixOf A) (matrixInverse A)=identity := by
  funext i j
  change sumV (fun k=>matrixOf A i k*col A j k)=unit i j
  rw [matrixOf_action,A.symm,col_spec]

theorem matrixInverse_left {n:Nat}(A:SPD (K:=K) n):
    matProduct (matrixInverse A) (matrixOf A)=identity := by
  funext i j
  have h:=congrFun (congrFun (matrixInverse_right A) j) i
  unfold matProduct at h ⊢
  have hs:(fun k=>matrixInverse A i k*matrixOf A k j)=
      (fun k=>matrixOf A j k*matrixInverse A k i) := by
    funext k;rw [matrixInverse_symm A i k,matrixOf_symm A k j];grind
  rw [hs,h]
  unfold identity unit
  by_cases he:i=j
  · subst j;rfl
  · simp [he,Ne.symm he]

#print axioms matrixInverse_right
#print axioms matrixInverse_left
end SmartNetworkDirichletMatrix
