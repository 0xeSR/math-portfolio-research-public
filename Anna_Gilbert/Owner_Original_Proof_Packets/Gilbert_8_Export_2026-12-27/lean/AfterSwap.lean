import SwapBound

/-! Direct check of the proposed further switch to the third pair.
No upper bound on the motion of the free pair in isolation is needed. -/
namespace Gilbert.AfterSwap

/-- Old labels are kept. A distance A crossed from a to b at cap w,
a demand B crossed from b to a. At the swap, feasibility gives B-w ≤ A.
Positive continuation at a implies La < B-w. No further move from b to
the free c can even tie, whatever the motion Lb on the occupied distance. -/
theorem no_third_pair {A B w La Lb Lc R D U : ℝ}
    (feasible : B-w ≤ A)
    (alive : 0 < R) (carried : R = B-w-La)
    (motion : Lc ≤ La+Lb)
    (occupied : D = A+w+Lb) (free : U ≤ w+Lc) :
    U + R ≤ D ∧ Lc < A+Lb ∧ ∀ v : ℝ, 0 ≤ v → U < D+v := by
  refine ⟨by linarith, by linarith, ?_⟩
  intro v hv
  linarith

/-- Each elementary motion affects exactly two slots, or no slot.
The sum over any interval obeys the same triangle inequality. -/
theorem total_motion {I : Type*} (s : Finset I) (a b c : I → ℝ)
    (h : ∀ i ∈ s, c i ≤ a i + b i) :
    ∑ i ∈ s, c i ≤ (∑ i ∈ s, a i) + ∑ i ∈ s, b i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

/-- The alternative way to stay disjoint is a reverse swap. Its two
required inequalities cannot both hold. -/
theorem no_reverse {A B w La Lb Da Db Ra Rb : ℝ} (pos : 0 < w)
    (dist : Db = A+w+Lb) (demand : Ra = B-w-La)
    (otherD : Da ≤ A+La) (otherR : B-Lb ≤ Rb) :
    ∀ v : ℝ, 0 ≤ v → ¬ (Db+v ≤ Da ∧ Rb ≤ Ra-v) := by
  rintro v hv ⟨u,t⟩
  linarith

end Gilbert.AfterSwap
#print axioms Gilbert.AfterSwap.no_third_pair
#print axioms Gilbert.AfterSwap.total_motion
#print axioms Gilbert.AfterSwap.no_reverse
