import SixSite
namespace Gilbert.SixSide
open Gilbert.Bivalued Gilbert.SixSite SimpleGraph Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}

def Flip (i j a b : X) := i=a ∧ j=b ∨ i=b ∧ j=a

structure Side (L : Layout H) (P : Ports H) (v : V) (f : X → ℤ) : Prop where
  range : ∀ i, 0 ≤ f i ∧ f i ≤ 6
  chain : ∀ i j, Near i j → |f i - f j| ≤ 1
  port : ∀ e : H.Dart, e.fst = v → e ∉ P →
    |f (left (L.slot e)) - f (right (L.slot e))| ≤ 1

def arm (L : Layout H) (P : Ports H) (d : H.Dart) (b : Bool) :=
  let a := left (L.slot d)
  let c := right (L.slot d)
  if b then spike a c (decide (d ∈ P)) else spike c a (decide (d ∈ P))

lemma diff (L : Layout H) (P : Ports H) (d : H.Dart) (b : Bool) (i j : X)
    (h : Flip i j (left (L.slot d)) (right (L.slot d)) → d ∉ P) :
    |arm L P d b i - arm L P d b j| ≤ 1 := by
  cases b <;> simp only [arm,Bool.false_eq_true,if_false,if_true] <;>
    apply Gilbert.SixSite.slope <;> intro a <;> simp only [decide_eq_false_iff_not] <;>
    apply h <;> unfold Flip <;> tauto

lemma arm_bounds (L : Layout H) (P : Ports H) (d : H.Dart) (b : Bool) (i : X) :
    0 ≤ arm L P d b i ∧ arm L P d b i ≤ 2 := by
  unfold arm
  split <;> exact spike_bound _ _ _ _

lemma arm_ok (L : Layout H) (P : Ports H) (d : H.Dart) (b : Bool) :
    Side L P d.fst (arm L P d b) := by
  constructor
  · intro i; have := arm_bounds L P d b i; omega
  · intro i j m
    apply diff
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) _
    · exact (proper _).2.1 m
    · exact (proper _).2.1 m.symm
  · intro e a m
    apply diff
    intro z
    have k := L.inj e d a (different _ _ z)
    rwa [← k]

omit [LinearOrder V] in
lemma invert {L : Layout H} {P : Ports H} {v : V} {g : X → ℤ} (h : Side L P v g) :
    Side L P v (fun i => 6-g i) := by
  constructor
  · intro i; have := h.range i; omega
  · intro i j m
    have := h.chain i j m
    rw [abs_le] at this ⊢; omega
  · intro e a m
    have := h.port e a m
    rw [abs_le] at this ⊢; omega

lemma cover_choice [Fintype V] [DecidableRel H.Adj] (P : Ports H) (h : bare H P = ∅)
    (d : H.Dart) : d ∈ P ∨ d.symm ∈ P := by
  by_contra! k
  have m : d.edge ∈ bare H P := by
    refine mem_filter.mpr ⟨by simp,?_⟩
    intro e a b
    rcases (dart_edge_eq_iff _ _).mp b with rfl|rfl
    · exact k.1 a
    · exact k.2 a
  simp [h] at m

end Gilbert.SixSide
#print axioms Gilbert.SixSide.arm_ok
