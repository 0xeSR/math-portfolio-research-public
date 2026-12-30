import Channel
namespace DualRail

def flipping (f : Fin 2) : Fin 2 := if f=0 then 1 else 0
def evenRail (x : Fin 4) : Bool := x==0 || x==3
def flipLow (x : Fin 4) : Fin 4 := if x=0 then 1 else if x=1 then 0 else if x=2 then 3 else 2

def repairIndex (x : Fin 4) (f : Fin 2) : Fin 4 × Fin 2 :=
  let f' := if evenRail x then flipping f else f
  (if f'=0 then x else flipLow x,f')
def unrepairIndex (x : Fin 4) (f : Fin 2) : Fin 4 × Fin 2 :=
  let y := if f=0 then x else flipLow x
  (y,if evenRail y then flipping f else f)

theorem fin2_cases (i : Fin 2) : i=0 ∨ i=1 := by omega

theorem repair_inverse (x : Fin 4) (f : Fin 2) : unrepairIndex (repairIndex x f).1 (repairIndex x f).2 = (x,f) := by
  rcases fin4_cases x with rfl|rfl|rfl|rfl <;> rcases fin2_cases f with rfl|rfl <;> decide +kernel

theorem inverse_repair (x : Fin 4) (f : Fin 2) : repairIndex (unrepairIndex x f).1 (unrepairIndex x f).2 = (x,f) := by
  rcases fin4_cases x with rfl|rfl|rfl|rfl <;> rcases fin2_cases f with rfl|rfl <;> decide +kernel

def repaired (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) (f g : Fin 2) : Rat :=
  let a := unrepairIndex x f
  let b := unrepairIndex y g
  if a.2=0 ∧ b.2=0 then pairChannel r s (encode rho) a.1 b.1 else 0

def flagTarget (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) (f g : Fin 2) : Rat :=
  if f=0 ∧ g=0 then (r*r)*encode rho x y
  else if f=1 ∧ g=1 ∧ x=1 ∧ y=1 then (s*s)*(rho 0 0 + rho 1 1) else 0

-- Exact three-wire permutation (two parity CNOTs, X on flag, then controlled rail flip).
-- This is the physical channel obtained with a fresh computational-zero ancilla.
theorem repair_flagged_channel (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) (f g : Fin 2) :
    repaired r s rho x y f g = flagTarget r s rho x y f g := by
  unfold repaired
  simp only [pair_channel_dualrail]
  rcases fin4_cases x with rfl|rfl|rfl|rfl <;> rcases fin4_cases y with rfl|rfl|rfl|rfl <;>
  rcases fin2_cases f with rfl|rfl <;> rcases fin2_cases g with rfl|rfl <;>
  simp [unrepairIndex,flipLow,evenRail,flipping,encode,erasure,flagTarget,Rat.mul_zero,Rat.add_zero,Rat.zero_add]

-- On each logical reference block the recovered survival channel is identity;
-- failure is the replacement by |0><0| with an explicit orthogonal flag.
theorem repaired_reference (r s : Rat) (rho : α → β → Fin 2 → Fin 2 → Rat) (a : α) (b : β) (x y : Fin 4) (f g : Fin 2) :
    repaired r s (rho a b) x y f g = flagTarget r s (rho a b) x y f g := repair_flagged_channel r s (rho a b) x y f g

end DualRail
