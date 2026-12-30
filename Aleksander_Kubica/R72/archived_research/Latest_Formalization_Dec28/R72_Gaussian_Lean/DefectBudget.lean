import Std
set_option autoImplicit false
namespace R72DefectBudget

/-- One ordered amplification factor (d ≥ 1) and additive error e per step.
An ordinary cluster has d=1; a defective cluster can have d>1. -/
def evolve : Nat → List (Nat × Nat) → Nat
| x, [] => x
| x, (d,e)::xs => evolve (d*x+e) xs

def amps : List (Nat × Nat) → Nat
| [] => 1
| (d,_)::xs => d*amps xs

def errors : List (Nat × Nat) → Nat
| [] => 0
| (_,e)::xs => e+errors xs

def valid : List (Nat × Nat) → Prop
| [] => True
| (d,_)::xs => 1≤d ∧ valid xs

theorem evolve_mono (x y : Nat) (h : x≤y) (xs : List (Nat × Nat)) :
    evolve x xs ≤ evolve y xs := by
  induction xs generalizing x y with
  | nil => exact h
  | cons f xs ih =>
    rcases f with ⟨d,e⟩
    exact ih _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left d h) e)

/-- Defect-only total amplification: ordinary steps do not introduce
an exponential factor. The theorem covers every finite order of steps. -/
theorem total_budget (x : Nat) (xs : List (Nat × Nat)) (h : valid xs) :
    evolve x xs ≤ amps xs * (x+errors xs) := by
  induction xs generalizing x with
  | nil => simp [evolve,amps,errors]
  | cons f xs ih =>
    rcases f with ⟨d,e⟩
    rcases h with ⟨hd,hxs⟩
    have h1 := ih (d*x+e) hxs
    have h2 := Nat.mul_le_mul_right (e+errors xs) hd
    have h3 : d*x+e+errors xs ≤ d*(x+(e+errors xs)) := by
      simp only [Nat.mul_add] at h2 ⊢
      simp at h2
      omega
    have h4 := Nat.mul_le_mul_left (amps xs) h3
    exact Nat.le_trans h1 (by simpa [amps,errors,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h4)

def factors (base : Nat) : List (Nat × Nat) → List (Nat × Nat)
| [] => []
| (k,e)::xs => (base^k,e)::factors base xs

def defects : List (Nat × Nat) → Nat
| [] => 0
| (k,_)::xs => k+defects xs

theorem factors_valid (base : Nat) (h : 1≤base) (xs : List (Nat × Nat)) :
    valid (factors base xs) := by
  induction xs with
  | nil => trivial
  | cons f xs ih =>
    rcases f with ⟨k,e⟩
    have hp : 1≤base^k := Nat.pow_pos (by omega)
    exact ⟨hp,ih⟩

theorem amps_factors (base : Nat) (xs : List (Nat × Nat)) :
    amps (factors base xs) = base^defects xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    rcases f with ⟨k,e⟩
    simp [factors,amps,defects,ih,Nat.pow_add]

theorem errors_factors (base : Nat) (xs : List (Nat × Nat)) :
    errors (factors base xs) = errors xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    rcases f with ⟨k,e⟩
    simp [factors,errors,ih]

/-- Only the total defect count enters the multiplier base^D. -/
theorem defect_only (base x : Nat) (hb : 1≤base) (xs : List (Nat × Nat)) :
    evolve x (factors base xs) ≤ base^defects xs*(x+errors xs) := by
  have h := total_budget x (factors base xs) (factors_valid base hb xs)
  simpa [amps_factors,errors_factors] using h

end R72DefectBudget
