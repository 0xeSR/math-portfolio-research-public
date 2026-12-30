import GilbertDPWork
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198ListMeter
open GilbertQ3 GilbertCachedDP GilbertDPSize GilbertDPWork
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def meteredRead : List (List Bin) → Nat → List Bin × Nat
| [],_ => ([],1)
| r::_,0 => (r,1)
| _::L,c+1 => let q:=meteredRead L c; (q.1,q.2+1)

theorem meteredRead_exact (L : List (List Bin)) (c : Nat) :
    (meteredRead L c).1=GilbertQ3.read L c := by
  induction L generalizing c with
  | nil => simp [meteredRead,GilbertQ3.read]
  | cons r L ih =>
    cases c with
    | zero => rfl
    | succ c => simpa [meteredRead,GilbertQ3.read] using ih c

theorem meteredRead_bound (L : List (List Bin)) (c : Nat) :
    (meteredRead L c).2≤c+1 := by
  induction L generalizing c with
  | nil => simp [meteredRead]
  | cons r L ih =>
    cases c with
    | zero => exact Nat.le_refl _
    | succ c =>
      have hh := ih c
      simp only [meteredRead]
      omega

def meterMap {α β : Type} (f : α → β) : List α → List β × Nat
| [] => ([],1)
| a::L => let R:=meterMap f L; (f a::R.1,R.2+2)

theorem meterMap_exact {α β : Type} (f : α → β) (L : List α) :
    (meterMap f L).1=L.map f ∧ (meterMap f L).2=2*L.length+1 := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a L ih =>
    simp only [meterMap,List.map_cons,List.length_cons]
    refine ⟨congrArg (List.cons (f a)) ih.1,?_⟩
    omega

def meterAppend {α : Type} : List α → List α → List α × Nat
| [],R => (R,1)
| a::L,R => let S:=meterAppend L R; (a::S.1,S.2+2)

theorem meterAppend_exact {α : Type} (L R : List α) :
    (meterAppend L R).1=L++R ∧ (meterAppend L R).2=2*L.length+1 := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a L ih =>
    simp only [meterAppend,List.cons_append,List.length_cons]
    refine ⟨congrArg (List.cons a) ih.1,?_⟩
    omega

def meterCombine (ser : Bool) (R : List Bin) : List Bin → List Bin×Nat
| [] => ([],1)
| a::L =>
  let A:=meterMap (fun b=>if ser then joinBin a b else both a b) R
  let B:=meterCombine ser R L
  let C:=meterAppend A.1 B.1
  (C.1,A.2+B.2+C.2+1)

theorem meterCombine_exact (ser : Bool) (L R : List Bin) :
    (meterCombine ser R L).1=combine ser L R ∧ (meterCombine ser R L).2=L.length*(4*R.length+3)+1 := by
  induction L with
  | nil => simp [meterCombine,combine]
  | cons a L ih =>
    let A := meterMap (fun b=>if ser then joinBin a b else both a b) R
    let B := meterCombine ser R L
    have hA := meterMap_exact (fun b=>if ser then joinBin a b else both a b) R
    have hB := meterAppend_exact A.1 B.1
    have hLen : A.1.length=R.length := by rw [hA.1,List.length_map]
    change (meterAppend A.1 B.1).1=combine ser (a::L) R ∧
      A.2+B.2+(meterAppend A.1 B.1).2+1=(a::L).length*(4*R.length+3)+1
    constructor
    · rw [hB.1,hA.1,ih.1]
      rfl
    · rw [hA.2,hB.2,hLen,ih.2,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def meterRawAux (ser : Bool) (L R : List (List Bin)) (c : Nat) : List Nat → List Bin×Nat
| [] => ([],1)
| a::A =>
  let l:=meteredRead L a
  let r:=meteredRead R (c-a)
  let p:=meterCombine ser r.1 l.1
  let q:=meterRawAux ser L R c A
  let z:=meterAppend p.1 q.1
  (z.1,l.2+r.2+p.2+q.2+z.2+1)

def meterRaw (ser : Bool) (L R : List (List Bin)) (c : Nat) : List Bin×Nat :=
  meterRawAux ser L R c (List.range (c+1))

theorem meterRawAux_exact (ser : Bool) (L R : List (List Bin)) (c : Nat) (A : List Nat) :
    (meterRawAux ser L R c A).1 =
      A.flatMap (fun a=>combine ser (GilbertQ3.read L a) (GilbertQ3.read R (c-a))) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [meterRawAux,(meterAppend_exact _ _).1,(meterCombine_exact _ _ _).1,
      meteredRead_exact,ih,List.flatMap_cons]

theorem meterRaw_exact (ser : Bool) (L R : List (List Bin)) (c : Nat) :
    (meterRaw ser L R c).1=raw ser L R c := meterRawAux_exact ser L R c _

def rawListStepUpper (Q C : Nat) : Nat :=
  2*(C+1) + Q*(4*Q+3)+1 + 2*(Q*Q)+1 + 1

theorem meterRawAux_bound (ser : Bool) (L R : List (List Bin)) (c Q C : Nat)
    (A : List Nat) (hc : c≤C) (hA : ∀ a∈A,a≤c)
    (hL : ∀ a, a≤C → (GilbertQ3.read L a).length≤Q)
    (hR : ∀ a, a≤C → (GilbertQ3.read R a).length≤Q) :
    (meterRawAux ser L R c A).2≤A.length*rawListStepUpper Q C+1 := by
  induction A with
  | nil => simp [meterRawAux]
  | cons a A ih =>
    let l:=meteredRead L a
    let r:=meteredRead R (c-a)
    let p:=meterCombine ser r.1 l.1
    let q:=meterRawAux ser L R c A
    have ha:=hA a (by simp)
    have hl : l.1.length≤Q := by rw [meteredRead_exact]; exact hL a (by omega)
    have hr : r.1.length≤Q := by rw [meteredRead_exact]; exact hR (c-a) (by omega)
    have hlc : l.2≤C+1 := Nat.le_trans (meteredRead_bound L a) (by omega)
    have hrc : r.2≤C+1 := Nat.le_trans (meteredRead_bound R (c-a)) (by omega)
    have hpc : p.2≤Q*(4*Q+3)+1 := by
      rw [(meterCombine_exact _ _ _).2]
      apply Nat.add_le_add_right
      exact Nat.mul_le_mul hl (by have hh:=Nat.mul_le_mul_left 4 hr; omega)
    have hpl : p.1.length≤Q*Q := by
      rw [(meterCombine_exact _ _ _).1,combine_length]
      exact Nat.mul_le_mul hl hr
    have hq : q.2≤A.length*rawListStepUpper Q C+1 := ih (fun x hx=>hA x (by simp [hx]))
    have hstep : l.2+r.2+p.2+(meterAppend p.1 q.1).2+1≤rawListStepUpper Q C := by
      rw [(meterAppend_exact _ _).2]
      unfold rawListStepUpper
      omega
    change l.2+r.2+p.2+q.2+(meterAppend p.1 q.1).2+1 ≤ (a::A).length*rawListStepUpper Q C+1
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem meterRaw_bound (_field : K) (io ser : Bool) (p q : Plan) (C c N : Nat) (hc : c≤C)
    (hp : GilbertIntervalConnection.leaves p≤N) (hq : GilbertIntervalConnection.leaves q≤N) :
    (meterRaw ser (rows (cache io C p)) (rows (cache io C q)) c).2≤
      (C+1)*rawListStepUpper (N*(C+1)) C+1 := by
  unfold meterRaw
  have hh:=meterRawAux_bound ser (rows (cache io C p)) (rows (cache io C q)) c (N*(C+1)) C
    (List.range (c+1)) hc
    (by intro a ha; have := List.mem_range.mp ha; omega)
    (by intro a ha; rw [cache_rows]; exact Nat.le_trans (row_length_bound (0:K) io p C a ha) (Nat.mul_le_mul_right _ hp))
    (by intro a ha; rw [cache_rows]; exact Nat.le_trans (row_length_bound (0:K) io q C a ha) (Nat.mul_le_mul_right _ hq))
  rw [List.length_range] at hh
  exact Nat.le_trans hh (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)

#print axioms meteredRead_exact
#print axioms meteredRead_bound
#print axioms meterMap_exact
#print axioms meterAppend_exact
#print axioms meterCombine_exact
#print axioms meterRawAux_exact
#print axioms meterRaw_exact
#print axioms meterRawAux_bound
#print axioms meterRaw_bound
end R198ListMeter

