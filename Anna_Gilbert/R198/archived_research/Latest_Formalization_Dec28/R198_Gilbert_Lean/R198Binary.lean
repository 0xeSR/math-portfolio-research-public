import Std
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R198Binary
def bit (b : Bool) : Nat := if b then 1 else 0

def value : List Bool→Nat
| []=>0
| b::bs=>bit b+2*value bs

theorem bit_le_one (b : Bool) : bit b≤1 := by cases b <;> decide

theorem value_bound (xs : List Bool) : value xs<2^xs.length := by
  induction xs with
  | nil=>decide
  | cons a xs ih=>
    have hb:=bit_le_one a
    simp only [value,List.length_cons,Nat.pow_succ]
    omega

def encode (n : Nat) : Nat→List Bool
| 0=>[]
| k+1=>decide (n%2=1)::encode (n/2) k

theorem encode_length (n k : Nat) : (encode n k).length=k := by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=>simp [encode,ih]

theorem encode_correct (n k : Nat) (h : n<2^k) : value (encode n k)=n := by
  induction k generalizing n with
  | zero=>simp [encode,value] at *;omega
  | succ k ih=>
    have hn : n/2<2^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [Nat.pow_succ] using h
    have hrec := ih (n/2) hn
    have hr := Nat.mod_add_div n 2
    have hmod : n%2<2 := Nat.mod_lt _ (by decide)
    simp only [encode,value,hrec]
    unfold bit
    by_cases he : n%2=1 <;> simp [he] <;> omega

def sumBit (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

def carryBit (a b c : Bool) : Bool := (a&&b)||((a||b)&&c)

theorem fullAdder (a b c : Bool) :
    bit a+bit b+bit c=bit (sumBit a b c)+2*bit (carryBit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def addWord : List Bool→List Bool→Bool→List Bool×Nat
| [],[],c=>([c],1)
| a::xs,b::ys,c=>
  let r:=addWord xs ys (carryBit a b c)
  (sumBit a b c::r.1,r.2+7)
| _,_,_=>([],1)

theorem addWord_spec (xs ys : List Bool) (c : Bool) (h : xs.length=ys.length) :
    let r:=addWord xs ys c
    r.1.length=xs.length+1 ∧
    value r.1=value xs+value ys+bit c ∧
    r.2=7*xs.length+1 := by
  induction xs generalizing ys c with
  | nil=>
    have hy : ys=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst ys
    simp [addWord,value]
  | cons a xs ih=>
    cases ys with
    | nil=>simp at h
    | cons b ys=>
      have hLen:xs.length=ys.length:=by simpa using h
      let r:=addWord xs ys (carryBit a b c)
      have hr:=ih ys (carryBit a b c) hLen
      change r.1.length=xs.length+1 ∧ value r.1=value xs+value ys+bit (carryBit a b c) ∧ r.2=7*xs.length+1 at hr
      have ha:=fullAdder a b c
      change (sumBit a b c::r.1).length=(a::xs).length+1 ∧
        value (sumBit a b c::r.1)=value (a::xs)+value (b::ys)+bit c ∧ r.2+7=7*(a::xs).length+1
      simp only [List.length_cons,value]
      omega

def diffBit (a b c : Bool) : Bool := sumBit a b c

def borrowBit (a b c : Bool) : Bool := (!a&&(b||c))||(b&&c)

theorem fullSubtractor (a b c : Bool) :
    bit a+2*bit (borrowBit a b c)=bit b+bit c+bit (diffBit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def subCore : List Bool→List Bool→Bool→(List Bool×Bool)×Nat
| [],[],c=>(([],c),1)
| a::xs,b::ys,c=>
  let r:=subCore xs ys (borrowBit a b c)
  ((diffBit a b c::r.1.1,r.1.2),r.2+7)
| _,_,c=>(([],c),1)

theorem subCore_spec (xs ys : List Bool) (c : Bool) (h : xs.length=ys.length) :
    let r:=subCore xs ys c
    r.1.1.length=xs.length ∧
    value xs+2^xs.length*bit r.1.2=value ys+bit c+value r.1.1 ∧
    r.2=7*xs.length+1 := by
  induction xs generalizing ys c with
  | nil=>
    have hy : ys=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst ys
    simp [subCore,value]
  | cons a xs ih=>
    cases ys with
    | nil=>simp at h
    | cons b ys=>
      have hLen : xs.length=ys.length := by simpa using h
      let r:=subCore xs ys (borrowBit a b c)
      have hr:=ih ys (borrowBit a b c) hLen
      change r.1.1.length=xs.length ∧
        value xs+2^xs.length*bit r.1.2=value ys+bit (borrowBit a b c)+value r.1.1 ∧
        r.2=7*xs.length+1 at hr
      have hs:=fullSubtractor a b c
      change (diffBit a b c::r.1.1).length=(a::xs).length ∧
        value (a::xs)+2^(a::xs).length*bit r.1.2=
          value (b::ys)+bit c+value (diffBit a b c::r.1.1) ∧ r.2+7=7*(a::xs).length+1
      simp only [List.length_cons,value,Nat.pow_succ]
      cases hb:r.1.2 <;> simp [hb,bit] at hr hs ⊢ <;> omega

theorem borrow_iff_less (xs ys : List Bool) (h : xs.length=ys.length) :
    (subCore xs ys false).1.2=true ↔ value xs<value ys := by
  let r:=subCore xs ys false
  have hr:=subCore_spec xs ys false h
  change r.1.1.length=xs.length ∧ value xs+2^xs.length*bit r.1.2=value ys+bit false+value r.1.1 ∧
    r.2=7*xs.length+1 at hr
  have hv:=value_bound r.1.1
  rw [hr.1] at hv
  have hx:=value_bound xs
  have hy:=value_bound ys
  rw [←h] at hy
  change r.1.2=true ↔ value xs<value ys
  cases hc:r.1.2 <;> simp [hc,bit] at hr ⊢ <;> omega

def zeroWord (n : Nat) : List Bool := List.replicate n false

theorem zeroWord_value (n : Nat) : value (zeroWord n)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold zeroWord at *
    simp [List.replicate_succ,value,bit,ih]

def subWord (xs ys : List Bool) : List Bool×Nat :=
  let r:=subCore xs ys false
  if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)

theorem subWord_spec (xs ys : List Bool) (h : xs.length=ys.length) :
    (subWord xs ys).1.length=xs.length ∧ value (subWord xs ys).1=value xs-value ys ∧
    (subWord xs ys).2≤8*xs.length+2 := by
  let r:=subCore xs ys false
  have hr:=subCore_spec xs ys false h
  change r.1.1.length=xs.length ∧
    value xs+2^xs.length*bit r.1.2=value ys+bit false+value r.1.1 ∧
    r.2=7*xs.length+1 at hr
  have hb:=borrow_iff_less xs ys h
  change r.1.2=true ↔ value xs<value ys at hb
  cases hc:r.1.2
  · have he : value ys≤value xs := by simp [hc] at hb;omega
    change (if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)).1.length=xs.length ∧
      value (if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)).1=value xs-value ys ∧
      (if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)).2≤8*xs.length+2
    simp [hc,bit] at hr ⊢
    omega
  · have he : value xs<value ys := hb.mp hc
    change (if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)).1.length=xs.length ∧
      value (if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)).1=value xs-value ys ∧
      (if r.1.2 then (zeroWord xs.length,r.2+xs.length+1) else (r.1.1,r.2+1)).2≤8*xs.length+2
    have hz:=zeroWord_value xs.length
    have hzl : (zeroWord xs.length).length=xs.length := by simp [zeroWord]
    simp [hc,bit] at hr
    simp [hc,hz,hzl]
    omega

def lessWord (xs ys : List Bool) : Bool×Nat :=
  let r:=subCore xs ys false
  (r.1.2,r.2)

theorem lessWord_spec (xs ys : List Bool) (h : xs.length=ys.length) :
    ((lessWord xs ys).1=true ↔ value xs<value ys) ∧ (lessWord xs ys).2=7*xs.length+1 :=
  ⟨borrow_iff_less xs ys h,(subCore_spec xs ys false h).2.2⟩

#print axioms bit_le_one
#print axioms value_bound
#print axioms encode_length
#print axioms encode_correct
#print axioms fullAdder
#print axioms addWord_spec
#print axioms fullSubtractor
#print axioms subCore_spec
#print axioms borrow_iff_less
#print axioms zeroWord_value
#print axioms subWord_spec
#print axioms lessWord_spec
end R198Binary

