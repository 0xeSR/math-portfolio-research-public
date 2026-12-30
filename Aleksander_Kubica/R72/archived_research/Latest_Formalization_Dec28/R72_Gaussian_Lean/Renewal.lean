import Std
set_option autoImplicit false
namespace R72Renewal

/-- Finite-horizon stopped weighted iid renewal. f and g are weighted
failure/success masses with common denominator D. On termination the
remaining steps are neutral, hence contribute D each. -/
def stopped (D f g : Nat) : Nat → Nat → Nat
| 0, 0 => 1
| 0, _+1 => 0
| t+1, 0 => D * stopped D f g t 0
| t+1, s+1 => f * stopped D f g t (s+1) + g * stopped D f g t s

theorem stopped_zero (D f g t : Nat) :
    stopped D f g t 0 = D^t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stopped, ih, Nat.pow_succ, Nat.mul_comm]

/-- Finite stopped-product upper bound C^s, for rational C=c/d.
The premise is f/D + (g/D)/C ≤ 1, expressed without division.
This works for any finite truncation and all s. -/
theorem stopped_bound (D f g c d : Nat)
    (h : f*c + g*d ≤ D*c) (t s : Nat) :
    d^s * stopped D f g t s ≤ c^s * D^t := by
  induction t generalizing s with
  | zero =>
    cases s <;> simp [stopped]
  | succ t ih =>
    cases s with
    | zero => simp [stopped_zero]
    | succ s =>
      have h1 := Nat.mul_le_mul_left f (ih (s+1))
      have h2 := Nat.mul_le_mul_left (g*d) (ih s)
      have h3 := Nat.add_le_add h1 h2
      have h4 := Nat.mul_le_mul_left (c^s*D^t) h
      have h5 : d^(s+1)*stopped D f g (t+1) (s+1)
          ≤ (c^s*D^t)*(f*c+g*d) := by
        simpa [stopped,Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
          Nat.mul_left_comm,Nat.mul_comm] using h3
      have h6 := Nat.le_trans h5 h4
      simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h6

/-- Expansion of the top-defect moment domination:
each selected term x has multiplier 1+eta*x at least eta*x,
while unselected terms are at least one.  eta=e/d is rational. -/
def prod (xs : List Nat) : Nat := xs.foldr (· * ·) 1

def includeWeight (e : Nat) : List (Bool × Nat) → Nat
| [] => 1
| (b,x)::xs => (if b then e*x else 1)*includeWeight e xs

def selectionCount : List (Bool × Nat) → Nat
| [] => 0
| (b,_)::xs => (if b then 1 else 0)+selectionCount xs

def selectedProduct : List (Bool × Nat) → Nat
| [] => 1
| (b,x)::xs => (if b then x else 1)*selectedProduct xs

def allWeight (e d : Nat) : List (Bool × Nat) → Nat
| [] => 1
| (_,x)::xs => (d+e*x)*allWeight e d xs

theorem include_factorization (e : Nat) (xs : List (Bool × Nat)) :
    includeWeight e xs = e^selectionCount xs * selectedProduct xs := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    rcases h with ⟨b,x⟩
    cases b <;> simp [includeWeight,selectionCount,selectedProduct,ih,
      Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- For a fixed selected subset, selected-product times eta^k is bounded
by the all-cluster product, cross-multiplied by d^length. -/
theorem top_products (e d : Nat) (xs : List (Bool × Nat)) :
    d^(xs.length - selectionCount xs) * includeWeight e xs ≤ allWeight e d xs := by
  induction xs with
  | nil => simp [selectionCount,includeWeight,allWeight]
  | cons h xs ih =>
    rcases h with ⟨b,x⟩
    have hcnt : selectionCount xs ≤ xs.length := by
      clear ih
      induction xs with
      | nil => simp [selectionCount]
      | cons h xs ih =>
        rcases h with ⟨s,y⟩
        cases s <;> simp [selectionCount] <;> omega
    cases b with
    | false =>
      have he : (x,x).1 = x := rfl
      have hn : (List.length xs + 1 - selectionCount xs) =
          List.length xs - selectionCount xs + 1 := by omega
      simp [selectionCount,includeWeight,allWeight,hn,Nat.pow_succ]
      have h1 := Nat.mul_le_mul_left d ih
      have h2 := Nat.mul_le_mul_right (allWeight e d xs) (show d ≤ d+e*x by omega)
      exact Nat.le_trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h1) h2
    | true =>
      have hn : (List.length xs + 1 - (1+selectionCount xs)) =
          List.length xs - selectionCount xs := by omega
      simp [selectionCount,includeWeight,allWeight,hn]
      have h1 := Nat.mul_le_mul_left (e*x) ih
      have h2 := Nat.mul_le_mul_right (allWeight e d xs) (show e*x ≤ d+e*x by omega)
      exact Nat.le_trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h1) h2

end R72Renewal
