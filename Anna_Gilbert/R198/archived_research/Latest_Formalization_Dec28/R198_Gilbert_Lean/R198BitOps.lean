import R198Binary
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R198BitOps
open R198Binary
inductive Op
| add | sub | lt | le | eq | min | max
deriving DecidableEq

def meaning (op : Op) (a b : Nat) : Nat :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .lt => bit (decide (a<b))
  | .le => bit (decide (a≤b))
  | .eq => bit (decide (a=b))
  | .min => min a b
  | .max => max a b

def run (op : Op) (a b : List Bool) : List Bool×Nat :=
  match op with
  | .add => addWord a b false
  | .sub => subWord a b
  | .lt => let q:=lessWord a b; ([q.1],q.2+1)
  | .le => let q:=lessWord b a; ([!q.1],q.2+2)
  | .eq =>
    let q:=lessWord a b
    let r:=lessWord b a
    ([!q.1 && !r.1],q.2+r.2+3)
  | .min => let q:=lessWord a b; (if q.1 then a else b,q.2+1)
  | .max => let q:=lessWord a b; (if q.1 then b else a,q.2+1)

theorem lessWord_bool (a b : List Bool) (h : a.length=b.length) :
    (lessWord a b).1=decide (value a<value b) := by
  have hh:=(lessWord_spec a b h).1
  by_cases he:value a<value b
  · simp [he] at hh ⊢
    exact hh
  · simp [he] at hh ⊢
    cases hs:(lessWord a b).1 <;> simp_all

theorem run_correct (op : Op) (a b : List Bool) (h : a.length=b.length) :
    value (run op a b).1=meaning op (value a) (value b) ∧
    (run op a b).2≤16*a.length+6 := by
  have hL:=lessWord_spec a b h
  have hR:=lessWord_spec b a h.symm
  have heL:=lessWord_bool a b h
  have heR:=lessWord_bool b a h.symm
  cases op with
  | add=>
    have hh:=addWord_spec a b false h
    simp [run,meaning,bit] at hh ⊢
    omega
  | sub=>
    have hh:=subWord_spec a b h
    simp [run,meaning]
    omega
  | lt=>
    simp [run,meaning,value,heL,hL.2]
    omega
  | le=>
    simp [run,meaning,value,heR,hR.2]
    by_cases he:value a≤value b
    · simp [show ¬value b<value a by omega,he]
      omega
    · simp [show value b<value a by omega,he]
      omega
  | eq=>
    simp [run,meaning,value,heL,heR,hL.2,hR.2]
    by_cases he:value a=value b
    · simp [he]
      omega
    · by_cases hh:value a<value b
      · simp [he,hh,show ¬value b<value a by omega]
        omega
      · simp [he,hh,show value b<value a by omega]
        omega
  | min=>
    simp [run,meaning,heL,hL.2]
    by_cases hh:value a<value b
    · simp [hh,Nat.min_eq_left (by omega : value a≤value b)]
      omega
    · simp [hh,Nat.min_eq_right (by omega : value b≤value a)]
      omega
  | max=>
    simp [run,meaning,heL,hL.2]
    by_cases hh:value a<value b
    · simp [hh,Nat.max_eq_right (by omega : value a≤value b)]
      omega
    · simp [hh,Nat.max_eq_left (by omega : value b≤value a)]
      omega

theorem encoded_primitive (op : Op) (x y k : Nat) (hx : x<2^k) (hy : y<2^k) :
    value (run op (encode x k) (encode y k)).1=meaning op x y ∧
    (run op (encode x k) (encode y k)).2≤16*k+6 := by
  have h:=run_correct op (encode x k) (encode y k) (by rw [encode_length,encode_length])
  rw [encode_correct x k hx,encode_correct y k hy,encode_length] at h
  exact h

#print axioms lessWord_bool
#print axioms run_correct
#print axioms encoded_primitive
end R198BitOps

