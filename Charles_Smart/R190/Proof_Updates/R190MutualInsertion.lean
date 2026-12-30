import Std
namespace R190MutualInsertion
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 3000000
structure SupportLayers (K X D : Type) [LT K] where
  depth : X → Nat
  project : D → X → K
  support : Nat → D → K
  inside : ∀ k x, k < depth x ↔ ∀ d, project d x < support k d
variable {K X D : Type} [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
variable (B : SupportLayers K X D) (I : X → SupportLayers K X D)
variable (sameProj : ∀ y, (I y).project = B.project)
variable (insertSupport : ∀ y k d, k ≤ B.depth y →
  ((I y).support k d = B.support k d ∧ B.project d y ≤ B.support k d) ∨
  ((I y).support k d = B.project d y ∧ B.support k d ≤ B.project d y))
theorem outside_witness (x : X) :
    ∃ d, B.support (B.depth x) d ≤ B.project d x := by
  classical
  have hn : ¬ ∀ d, B.project d x < B.support (B.depth x) d := by
    intro h
    exact Nat.lt_irrefl _ ((B.inside _ _).2 h)
  obtain ⟨d,hd⟩ := Classical.not_forall.mp hn
  exact ⟨d, by grind⟩
include insertSupport
theorem earlier_layer_unchanged (y : X) (k : Nat) (hk : k < B.depth y) (d : D) :
    (I y).support k d = B.support k d := by
  have hp := ((B.inside k y).1 hk) d
  have hs := insertSupport y k d (by omega)
  grind
include sameProj
theorem shallower_not_increased (x y : X) (h : B.depth x < B.depth y) :
    ¬ B.depth x < (I y).depth x := by
  intro hi
  obtain ⟨d,hd⟩ := outside_witness B x
  have hp := ((I y).inside (B.depth x) x).1 hi d
  rw [sameProj y, earlier_layer_unchanged B I insertSupport y _ h d] at hp
  grind
theorem self_not_increased (y : X) :
    ¬ B.depth y < (I y).depth y := by
  intro hi
  obtain ⟨d,hd⟩ := outside_witness B y
  have hp := ((I y).inside (B.depth y) y).1 hi d
  rw [sameProj y] at hp
  have hs := insertSupport y (B.depth y) d (by omega)
  grind
theorem self_not_decreased (y : X) :
    B.depth y ≤ (I y).depth y := by
  by_cases hn : B.depth y ≤ (I y).depth y
  · exact hn
  · exfalso
    have hk : (I y).depth y < B.depth y := by omega
    have hinside : ∀ d, (I y).project d y < (I y).support ((I y).depth y) d := by
      intro d
      rw [sameProj y, earlier_layer_unchanged B I insertSupport y _ hk d]
      exact ((B.inside _ y).1 hk) d
    have hb := ((I y).inside _ y).2 hinside
    omega
theorem self_insertion_depth (y : X) :
    (I y).depth y = B.depth y := by
  have h1 := self_not_increased B I sameProj insertSupport y
  have h2 := self_not_decreased B I sameProj insertSupport y
  omega
theorem same_depth_no_mutual (x y : X) (heq : B.depth x = B.depth y)
    (hxy : B.depth x < (I y).depth x) :
    ¬ B.depth y < (I x).depth y := by
  intro hyx
  obtain ⟨d,hd⟩ := outside_witness B x
  have hx := ((I y).inside (B.depth x) x).1 hxy d
  have hy := ((I x).inside (B.depth y) y).1 hyx d
  rw [sameProj y] at hx
  rw [sameProj x] at hy
  have hs1 := insertSupport y (B.depth x) d (by omega)
  have hs2 := insertSupport x (B.depth y) d (by omega)
  grind
theorem no_mutual_depth (x y : X) :
    ¬ (B.depth x < (I y).depth x ∧ B.depth y < (I x).depth y) := by
  intro h
  by_cases h1 : B.depth x < B.depth y
  · exact shallower_not_increased B I sameProj insertSupport x y h1 h.1
  by_cases h2 : B.depth y < B.depth x
  · exact shallower_not_increased B I sameProj insertSupport y x h2 h.2
  exact same_depth_no_mutual B I sameProj insertSupport x y (by omega) h.1 h.2
end R190MutualInsertion
#print axioms R190MutualInsertion.outside_witness
#print axioms R190MutualInsertion.earlier_layer_unchanged
#print axioms R190MutualInsertion.shallower_not_increased
#print axioms R190MutualInsertion.self_insertion_depth
#print axioms R190MutualInsertion.same_depth_no_mutual
#print axioms R190MutualInsertion.no_mutual_depth
