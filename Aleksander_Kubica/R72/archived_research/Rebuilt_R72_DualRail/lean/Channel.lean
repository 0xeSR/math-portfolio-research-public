import Std
namespace DualRail

def sum4 (f : Fin 4 → Rat) : Rat := ((f 0 + f 1) + f 2) + f 3
def kAD (r s : Rat) (k x y : Fin 2) : Rat :=
  if k=0 then if x=y then if y=0 then 1 else r else 0
  else if x=0 ∧ y=1 then s else 0

def hi (i : Fin 4) : Fin 2 := ⟨i.val/2,by omega⟩
def lo (i : Fin 4) : Fin 2 := ⟨i.val%2,by omega⟩
@[simp] theorem hi0 : hi 0 = 0 := by decide
@[simp] theorem lo0 : lo 0 = 0 := by decide
@[simp] theorem hi1 : hi 1 = 0 := by decide
@[simp] theorem lo1 : lo 1 = 1 := by decide
@[simp] theorem hi2 : hi 2 = 1 := by decide
@[simp] theorem lo2 : lo 2 = 0 := by decide
@[simp] theorem hi3 : hi 3 = 1 := by decide
@[simp] theorem lo3 : lo 3 = 1 := by decide
def kPair (r s : Rat) (k x y : Fin 4) : Rat := kAD r s (hi k) (hi x) (hi y) * kAD r s (lo k) (lo x) (lo y)

def encode (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) : Rat :=
  if x=1 then if y=1 then rho 0 0 else if y=2 then rho 0 1 else 0
  else if x=2 then if y=1 then rho 1 0 else if y=2 then rho 1 1 else 0 else 0

def pairChannel (r s : Rat) (rho : Fin 4 → Fin 4 → Rat) (x y : Fin 4) : Rat :=
  sum4 (fun k => sum4 (fun a => sum4 (fun b => kPair r s k x a * rho a b * kPair r s k y b)))

def erasure (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) : Rat := if x=0 ∧ y=0 then rho 0 0 + rho 1 1 else 0

theorem fin4_cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega

theorem pair_channel_dualrail (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) :
    pairChannel r s (encode rho) x y = (r*r)*encode rho x y + (s*s)*erasure rho x y := by
  rcases fin4_cases x with rfl|rfl|rfl|rfl <;> rcases fin4_cases y with rfl|rfl|rfl|rfl <;>
  simp [pairChannel,sum4,kPair,kAD,encode,erasure,Rat.zero_mul,Rat.mul_zero,Rat.add_zero,Rat.zero_add,Rat.one_mul,Rat.mul_one] <;>
  grind

-- Entrywise identity is unchanged in every reference matrix block or complex component.
theorem reference_dualrail (r s : Rat) (rho : α → β → Fin 2 → Fin 2 → Rat) (a : α) (b : β) (x y : Fin 4) :
    pairChannel r s (encode (rho a b)) x y = (r*r)*encode (rho a b) x y + (s*s)*erasure (rho a b) x y := pair_channel_dualrail r s (rho a b) x y

end DualRail
