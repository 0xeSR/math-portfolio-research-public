import Mathlib

/-! Q5. A walk in the undirected base graph is represented by its signed
topological increments. Each increment is a nonzero integer. -/
namespace Gilbert.Deficit

def weight (xs : List ℤ) := (xs.map Int.natAbs).sum

lemma excess (xs : List ℤ) (h : ∀ x ∈ xs, x ≠ 0) :
    xs.sum ≤ (weight xs : ℤ) ∧
    ((weight xs : ℤ) = xs.sum ↔ ∀ x ∈ xs, 0 < x) := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨hle, heq⟩ := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [List.sum_cons, List.forall_mem_cons]
    have hw : weight (x :: xs) = x.natAbs + weight xs := rfl
    rw [hw, Nat.cast_add, ← heq]
    omega

/-- The private path has weights Z and Z - Δ - 1. Its cycle with the
base walk is broken at Z exactly for a directed path, always by one. -/
theorem deficit_one (xs : List ℤ) (h : ∀ x ∈ xs, x ≠ 0) (Z Δ : ℤ)
    (ht : xs.sum = Δ) :
    let δ := Z - (Z - Δ - 1 + (weight xs : ℤ))
    (0 < δ ↔ ∀ x ∈ xs, 0 < x) ∧ (0 < δ → δ = 1) := by
  obtain ⟨hle, heq⟩ := excess xs h
  dsimp
  rw [← heq]
  omega

/-- Abstract support projection. P ranges over the directed demand paths,
S over selected original arcs, and B over touched private copies. -/
theorem project {E I : Type*} (m : ℕ) (P : I → Finset E → Prop)
    (S : Finset E) (B : Finset (I × Fin (m + 1)))
    (hsize : B.card ≤ m)
    (hit : ∀ i p, P i p → ∀ j, (∃ e ∈ p, e ∈ S) ∨ (i, j) ∈ B) :
    ∀ i p, P i p → ∃ e ∈ p, e ∈ S := by
  classical
  intro i p hp
  by_contra hn
  have hsub : Finset.univ.image (fun j : Fin (m + 1) => (i, j)) ⊆ B := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hit i p hp j).resolve_left hn
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd hab),
    Finset.card_univ, Fintype.card_fin] at h
  omega

end Gilbert.Deficit

#print axioms Gilbert.Deficit.deficit_one
#print axioms Gilbert.Deficit.project
