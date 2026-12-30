import PositiveReduction
import Q5Reduction

/-! A transitive relation determines a pseudometric at additive distance
at most one from an integer rank line. Used for an explicit repair. -/
namespace Gilbert.RankMetric
open scoped Classical
open Gilbert.Glue SimpleGraph
variable {V : Type*} (r : V → ℤ) (R : V → V → Prop)

def Tight (x y : V) :=
  (r x ≤ r y → R x y) ∧ (r y ≤ r x → R y x)

noncomputable def gap (x y : V) : ℤ :=
  |r y - r x| + if Tight r R x y then 0 else 1

lemma gap_symm (x y : V) : gap r R x y = gap r R y x := by
  unfold gap Tight
  rw [abs_sub_comm,and_comm]

lemma gap_tri (trans : ∀ x y z, R x y → R y z → R x z) (x y z : V) :
    gap r R x z ≤ gap r R x y + gap r R y z := by
  have t : Tight r R x y → Tight r R y z →
      |r z - r x| = |r y - r x| + |r z - r y| → Tight r R x z := by
    intro a b eq
    simp only [abs_eq_max_neg] at eq
    exact ⟨fun h => trans x y z (a.1 (by omega)) (b.1 (by omega)),
      fun h => trans z y x (b.2 (by omega)) (a.2 (by omega))⟩
  unfold gap
  have l := abs_sub_le (r z) (r y) (r x)
  split_ifs <;> try omega
  by_contra bad
  apply (show ¬ Tight r R x z by assumption)
  apply t <;> first | assumption | omega

noncomputable def readout (x y : V) : ℝ := gap r R x y

lemma pseudometric [Fintype V] [DecidableEq V] (refl : ∀ x, R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) :
    PM Finset.univ (readout r R) := by
  constructor
  · intro x _
    simp [readout,gap,Tight,refl]
  · intro x _ y _
    unfold readout; rw [gap_symm]
  · intro x _ y _ z _
    unfold readout
    exact_mod_cast gap_tri r R trans x y z

noncomputable def price : Sym2 V → ℝ := Sym2.lift ⟨readout r R,fun x y => by
  unfold readout; rw [gap_symm]⟩

theorem valid [Fintype V] (G : SimpleGraph V)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z) :
    Cut.Consistent G (price r R) := by
  classical
  exact MetricBridge.restrict_pm G _ _ (pseudometric r R refl trans) (fun _ _ _ => rfl)

end Gilbert.RankMetric
#print axioms Gilbert.RankMetric.valid
