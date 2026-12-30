import Repair
namespace DualRail

def bothRailX (x : Fin 4) : Fin 4 := if x=0 then 3 else if x=1 then 2 else if x=2 then 1 else 0
def logicalX (rho : Fin 2 → Fin 2 → Rat) (a b : Fin 2) := rho (flipping a) (flipping b)

def xTwirl (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) (f g : Fin 2) : Rat :=
  (repaired r s rho x y f g + repaired r s (logicalX rho) (bothRailX x) (bothRailX y) f g) / 2

def twirlTarget (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) (f g : Fin 2) : Rat :=
  if f=0 ∧ g=0 then (r*r)*encode rho x y
  else if f=1 ∧ g=1 ∧ x=y ∧ (x=1 ∨ x=2) then (s*s)*(rho 0 0+rho 1 1)/2 else 0

theorem exact_flagged_depolarizing_channel (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (x y : Fin 4) (f g : Fin 2) :
    xTwirl r s rho x y f g = twirlTarget r s rho x y f g := by
  unfold xTwirl; rw [repair_flagged_channel,repair_flagged_channel]
  rcases fin4_cases x with rfl|rfl|rfl|rfl <;> rcases fin4_cases y with rfl|rfl|rfl|rfl <;>
  rcases fin2_cases f with rfl|rfl <;> rcases fin2_cases g with rfl|rfl <;>
  simp [flagTarget,twirlTarget,bothRailX,encode,logicalX,flipping,Rat.mul_zero,Rat.add_zero,Rat.zero_add] <;> grind

-- The same identity acts on every reference block, not only product states.
theorem actual_reference_flagged_depolarizer (r s : Rat) (rho : α → β → Fin 2 → Fin 2 → Rat) (a : α) (b : β) (x y : Fin 4) (f g : Fin 2) :
    xTwirl r s (rho a b) x y f g = twirlTarget r s (rho a b) x y f g := exact_flagged_depolarizing_channel r s (rho a b) x y f g

-- Arbitrary reference-block trace on physical rail space, summed over both flags.
def totalTrace (r : Fin 4 → Fin 4 → Fin 2 → Fin 2 → Rat) : Rat := sum4 (fun x => r x x 0 0 + r x x 1 1)

theorem trace_preservation_flagged (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (h : r*r+s*s=1) :
    totalTrace (xTwirl r s rho) = rho 0 0+rho 1 1 := by
  unfold totalTrace sum4
  simp only [exact_flagged_depolarizing_channel]
  simp [twirlTarget,encode,Rat.mul_zero,Rat.add_zero,Rat.zero_add]
  grind

end DualRail
