import Mathlib
/-!
Arithmetic inside the disjoint-trace and joint-trace lemmas of pathwidth_three.md.
A and B are the distance and positive demand on the source before a switch.
x, y, z count motion of the source, destination and third pair respectively.
The combinatorial trace choices and the counting argument are outside this file.
-/
namespace Gilbert.PathThree

theorem disjointDistance {A w H x y z da db : ℝ}
    (ht : x ≤ y + z) (hh : z < H) (hw : H ≤ w)
    (ha : da ≤ A + x) (hb : db = A + w + y) : da < db := by
  linarith

theorem disjointDemand {B w H x y z ra rb rc : ℝ}
    (ht : x ≤ y + z) (hw : H ≤ w)
    (ha : B - x ≤ ra) (hb : rb = B - w - y)
    (hc : rc = H - z) (pb : 0 < rb) (pc : 0 < rc) :
    rb + rc ≤ ra ∧ rb < ra ∧ rc < ra := by
  constructor
  · linarith
  constructor <;> linarith

/-- Until expiry the residual third demand cannot spread, and neither possible
destination can be reached by a second joint switch. -/
theorem jointBeforeExpiry {A B w H x y z da db dc : ℝ}
    (ht : x ≤ y + z) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : z < w)
    (hab : B ≤ A) (hb : w < B) (hh : H ≤ w)
    (ha : da ≤ A + x) (hd : db = A + w + y) (hc : dc ≤ w + z)
    (tri : db ≤ da + dc) :
    max 0 (H - z) < da ∧ max 0 (H - z) < db ∧ da < db ∧ dc < db := by
  refine ⟨max_lt ?_ ?_, max_lt ?_ ?_, ?_, ?_⟩ <;> linarith

theorem expiryTest {H z v : ℝ} (hv : 0 ≤ v) :
    max 0 (H - z) ≤ v ↔ H ≤ v + z := by
  rw [max_le_iff]
  exact ⟨fun p => by linarith [p.2], fun h => ⟨hv, by linarith⟩⟩

end Gilbert.PathThree
#print axioms Gilbert.PathThree.disjointDistance
#print axioms Gilbert.PathThree.disjointDemand
#print axioms Gilbert.PathThree.jointBeforeExpiry
#print axioms Gilbert.PathThree.expiryTest
