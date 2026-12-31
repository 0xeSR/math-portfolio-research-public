import Std
namespace RealSevenBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0
def f (a b c : Fin 7) : Nat := a.val*b.val+a.val*c.val+b.val*c.val
theorem forest_bound : ∀ a b c : Fin 7, a.val+b.val+c.val ≤ 6 → f a b c ≤ 12 := by decide
theorem forest_seven : ∀ a b c : Fin 7, a.val+b.val+c.val ≤ 6 → f a b c = 7 →
    (a.val=3 ∧ b.val=1 ∧ c.val=1) ∨ (a.val=1 ∧ b.val=3 ∧ c.val=1) ∨ (a.val=1 ∧ b.val=1 ∧ c.val=3) := by decide
theorem attachment_tree_count : ∀ p q : Fin 7, p.val+q.val=3 → 0<q.val → q.val*(2*p.val+1) ≠ 8 := by decide
theorem theta_eight : ∀ a b c : Fin 7, (a.val+b.val+c.val ≤ 6 ∧ 0<a.val ∧ 0<b.val ∧ 0<c.val ∧ f a b c = 8) →
    (a.val=1 ∧ b.val=2 ∧ c.val=2) ∨ (a.val=2 ∧ b.val=1 ∧ c.val=2) ∨ (a.val=2 ∧ b.val=2 ∧ c.val=1) := by decide
theorem two_cycles_bound : ∀ a b : Fin 7, 2≤a.val → 2≤b.val → a.val+b.val≤6 → a.val*b.val≤9 := by decide
theorem two_cycles_eight : ∀ a b : Fin 7, 2≤a.val → 2≤b.val → a.val+b.val≤6 → a.val*b.val=8 →
    (a.val=2 ∧ b.val=4) ∨ (a.val=4 ∧ b.val=2) := by decide
-- Rational candidate lists from the bicyclic cores, cleared denominators.
def allowed : List (Nat × Nat) := [(1,2),(3,4),(1,1),(5,4),(3,2),(5,8)]
theorem not_seven_eighths : allowed.all (fun r => 8*r.1 != 7*r.2) = true := by decide
#print axioms forest_bound
#print axioms forest_seven
#print axioms attachment_tree_count
#print axioms theta_eight
#print axioms two_cycles_bound
#print axioms two_cycles_eight
#print axioms not_seven_eighths
end RealSevenBounds
