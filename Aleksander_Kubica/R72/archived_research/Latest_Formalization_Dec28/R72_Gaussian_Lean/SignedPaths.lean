import Std
set_option autoImplicit false
namespace R72SignedPaths

/-- Exact signed scalar/non-scalar transfer blocks. -/
structure M2 where
  ss : Int
  sr : Int
  rs : Int
  rr : Int

def add (A B : M2) : M2 :=
  ⟨A.ss+B.ss,A.sr+B.sr,A.rs+B.rs,A.rr+B.rr⟩

def mul (A B : M2) : M2 :=
  ⟨A.ss*B.ss+A.sr*B.rs,
   A.ss*B.sr+A.sr*B.rr,
   A.rs*B.ss+A.rr*B.rs,
   A.rs*B.sr+A.rr*B.rr⟩

def ident : M2 := ⟨1,0,0,1⟩

theorem add_mul (A B C : M2) :
    mul (add A B) C = add (mul A C) (mul B C) := by
  cases A; cases B; cases C
  simp [add,mul,Int.add_mul,Int.add_assoc,Int.add_left_comm]

theorem mul_add (A B C : M2) :
    mul A (add B C) = add (mul A B) (mul A C) := by
  cases A; cases B; cases C
  simp [add,mul,Int.mul_add,Int.add_assoc,Int.add_left_comm]

theorem mul_assoc (A B C : M2) :
    mul (mul A B) C = mul A (mul B C) := by
  cases A; cases B; cases C
  simp [mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.add_assoc,Int.add_left_comm]

theorem mul_ident (A : M2) : mul A ident = A := by
  cases A
  simp [mul,ident]

theorem ident_mul (A : M2) : mul ident A = A := by
  cases A
  simp [mul,ident]

def mprod : List M2 → M2
| [] => ident
| A::xs => mul A (mprod xs)

def msum : List M2 → M2
| [] => ⟨0,0,0,0⟩
| A::xs => add A (msum xs)

theorem msum_append (xs ys : List M2) : msum (xs++ys) = add (msum xs) (msum ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,msum]
    cases h : msum ys <;> simp [add]
  | cons A xs ih =>
    simp only [List.cons_append,msum,ih]
    cases A; cases (msum xs); cases (msum ys)
    simp [add,Int.add_assoc]

theorem msum_map_mul (A : M2) (xs : List M2) :
    msum (xs.map (mul A)) = mul A (msum xs) := by
  induction xs with
  | nil => cases A; simp [msum,mul]
  | cons B xs ih => simp [msum,ih,mul_add]

/-- All choices of H or E from an ordered gap list. -/
def expansions : List (M2 × M2) → List M2
| [] => [ident]
| (H,E)::xs => (expansions xs).map (mul H) ++ (expansions xs).map (mul E)

/-- Noncommutative signed H+E expansion: no positivity, commutativity or
stochasticity assumptions required on the transfer factors. -/
theorem signed_expand (xs : List (M2 × M2)) :
    mprod (xs.map (fun p => add p.1 p.2)) = msum (expansions xs) := by
  induction xs with
  | nil => simp [mprod,expansions,msum,add,ident]
  | cons h xs ih =>
    rcases h with ⟨H,E⟩
    simp [mprod,expansions,msum_append,msum_map_mul,ih,add_mul]

def nUP (s : Bool) : List Bool → Nat
| [] => 0
| t::xs => (if !s && t then 1 else 0) + nUP t xs

def nDOWN (s : Bool) : List Bool → Nat
| [] => 0
| t::xs => (if s && !t then 1 else 0) + nDOWN t xs

def endState (s : Bool) : List Bool → Bool
| [] => s
| t::xs => endState t xs

def indicator (s : Bool) : Nat := if s then 1 else 0

theorem path_balance (s : Bool) (xs : List Bool) :
    nUP s xs + indicator s = nDOWN s xs + indicator (endState s xs) := by
  induction xs generalizing s with
  | nil => simp [nUP,nDOWN,endState]
  | cons t xs ih =>
    cases s <;> cases t
    · change 0+nUP false xs+0 = 0+nDOWN false xs+indicator (endState false xs)
      have H := ih false
      change nUP false xs+0 = nDOWN false xs+indicator (endState false xs) at H
      omega
    · change 1+nUP true xs+0 = 0+nDOWN true xs+indicator (endState true xs)
      have H := ih true
      change nUP true xs+1 = nDOWN true xs+indicator (endState true xs) at H
      omega
    · change 0+nUP false xs+1 = 1+nDOWN false xs+indicator (endState false xs)
      have H := ih false
      change nUP false xs+0 = nDOWN false xs+indicator (endState false xs) at H
      omega
    · change 0+nUP true xs+1 = 0+nDOWN true xs+indicator (endState true xs)
      have H := ih true
      change nUP true xs+1 = nDOWN true xs+indicator (endState true xs) at H
      omega

theorem equal_roundtrips (s : Bool) (xs : List Bool) (h : endState s xs=s) :
    nUP s xs = nDOWN s xs := by
  have H := path_balance s xs
  rw [h] at H
  omega

/-- Directed entry factors of an integer-scaled transfer path.
An arbitrary signed coefficient can be chosen for each transition. -/
def pathNumerator (q : Int) (f : Bool → Bool → Int) (s : Bool) : List Bool → Int
| [] => 1
| t::xs => ((if !s && t then q else 1)*f s t) * pathNumerator q f t xs

def plainNumerator (f : Bool → Bool → Int) (s : Bool) : List Bool → Int
| [] => 1
| t::xs => f s t * plainNumerator f t xs

theorem entry_factorization (q : Int) (f : Bool → Bool → Int)
    (s : Bool) (xs : List Bool) :
    pathNumerator q f s xs = q ^ (nUP s xs) * plainNumerator f s xs := by
  induction xs generalizing s with
  | nil => simp [pathNumerator,plainNumerator,nUP]
  | cons t xs ih =>
    cases s <;> cases t <;> simp [pathNumerator,plainNumerator,nUP,ih,Int.pow_add,Int.pow_one,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem closed_entry_factorization (q : Int) (f : Bool → Bool → Int)
    (s : Bool) (xs : List Bool) (h : endState s xs=s) :
    pathNumerator q f s xs = q^(nDOWN s xs) * plainNumerator f s xs := by
  rw [entry_factorization,equal_roundtrips s xs h]

/-- Coefficients may vary arbitrarily at every gap/run; the time index is
the number of remaining transitions, merely a reversed indexing convention. -/
def varyingNumerator (q : Int) (f : Nat→Bool→Bool→Int) (s : Bool) : List Bool → Int
| [] => 1
| t::xs => ((if !s && t then q else 1)*f xs.length s t) *
    varyingNumerator q f t xs

def varyingPlain (f : Nat→Bool→Bool→Int) (s : Bool) : List Bool → Int
| [] => 1
| t::xs => f xs.length s t*varyingPlain f t xs

theorem varying_entry_factorization (q : Int) (f : Nat→Bool→Bool→Int)
    (s : Bool) (xs : List Bool) :
    varyingNumerator q f s xs=q^nUP s xs*varyingPlain f s xs := by
  induction xs generalizing s with
  | nil => simp [varyingNumerator,varyingPlain,nUP]
  | cons t xs ih =>
    cases s <;> cases t <;> simp [varyingNumerator,varyingPlain,nUP,ih,Int.pow_add,Int.pow_one,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem varying_closed_factorization (q : Int) (f : Nat→Bool→Bool→Int)
    (s : Bool) (xs : List Bool) (h : endState s xs=s) :
    varyingNumerator q f s xs=q^nDOWN s xs*varyingPlain f s xs := by
  rw [varying_entry_factorization,equal_roundtrips s xs h]

/-- Number of all noncommutative H/E terms is exactly 2^number of gaps;
this is an upper cardinality before zero-term elimination. -/
theorem expansion_count (xs : List (M2 × M2)) :
    (expansions xs).length=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    rcases h with ⟨H,E⟩
    simp [expansions,ih,Nat.pow_succ,Nat.mul_two]

/-- Abstract noncommuting operator algebra: these are data-level law
hypotheses, not axioms of Lean. The expansion proof does not use scalar
matrix entries, commutativity of composition, positivity or an operator norm. -/
class OperatorAlgebra (A : Type) where
  zero : A
  ident : A
  add : A→A→A
  comp : A→A→A
  add_assoc : ∀ x y z, add (add x y) z=add x (add y z)
  zero_add : ∀ x, add zero x=x
  add_zero : ∀ x, add x zero=x
  comp_zero : ∀ x, comp x zero=zero
  comp_add : ∀ x y z, comp x (add y z)=add (comp x y) (comp x z)
  add_comp : ∀ x y z, comp (add x y) z=add (comp x z) (comp y z)

section General
variable {A : Type} [OperatorAlgebra A]
def opSum : List A → A
| [] => OperatorAlgebra.zero
| x::xs => OperatorAlgebra.add x (opSum xs)
def opProd : List A → A
| [] => OperatorAlgebra.ident
| x::xs => OperatorAlgebra.comp x (opProd xs)
def opChoices : List (A×A) → List A
| [] => [OperatorAlgebra.ident]
| (H,E)::xs =>
  (opChoices xs).map (OperatorAlgebra.comp H) ++
  (opChoices xs).map (OperatorAlgebra.comp E)

theorem op_sum_append (xs ys : List A) :
    opSum (xs++ys)=OperatorAlgebra.add (opSum xs) (opSum ys) := by
  induction xs with
  | nil => simp [opSum,OperatorAlgebra.zero_add]
  | cons x xs ih => simp [opSum,ih,OperatorAlgebra.add_assoc]

theorem op_sum_comp (x : A) (xs : List A) :
    opSum (xs.map (OperatorAlgebra.comp x))=OperatorAlgebra.comp x (opSum xs) := by
  induction xs with
  | nil => simp [opSum,OperatorAlgebra.comp_zero]
  | cons y xs ih => simp [opSum,ih,OperatorAlgebra.comp_add]

theorem arbitrary_operator_expansion (xs : List (A×A)) :
    opProd (xs.map (fun p=>OperatorAlgebra.add p.1 p.2))=opSum (opChoices xs) := by
  induction xs with
  | nil => simp [opProd,opChoices,opSum,OperatorAlgebra.add_zero]
  | cons h xs ih =>
    rcases h with ⟨H,E⟩
    simp [opProd,opChoices,op_sum_append,op_sum_comp,ih,OperatorAlgebra.add_comp]
end General

instance : OperatorAlgebra M2 where
  zero := ⟨0,0,0,0⟩
  ident := ident
  add := add
  comp := mul
  add_assoc := by intros x y z; cases x; cases y; cases z; simp [add,Int.add_assoc]
  zero_add := by intro x; cases x; simp [add]
  add_zero := by intro x; cases x; simp [add]
  comp_zero := by intro x; cases x; simp [mul]
  comp_add := mul_add
  add_comp := add_mul

end R72SignedPaths
