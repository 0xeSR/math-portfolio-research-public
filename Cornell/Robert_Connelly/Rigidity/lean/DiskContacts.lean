import Mathlib
/-!
# Contacts without the packing condition (Connelly, Gortler, Theran, arXiv 1809.02006, Question 5.5)
If only the equations `|p_i - p_j|² = (r_i + r_j)²` are required, then for all radii (generic ones included) the graph `K_{4,4}` has a
solution in the plane with 16 contacts, more than `2n - 3 = 13`. The same holds for every bipartite graph.
-/
namespace DiskContacts

/-- Every bipartite graph has a solution for all radii: put one class on the right and the other on the left of the origin. -/
theorem bipartite {V : Type*} (G : SimpleGraph V) (side : V → Bool) (hG : ∀ i j, G.Adj i j → side i ≠ side j) (r : V → ℝ) :
    ∃ p : V → ℝ × ℝ, ∀ i j, G.Adj i j → ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2 = (r i + r j) ^ 2 := by
  refine ⟨fun i => (if side i then r i else -r i, 0), fun i j h => ?_⟩
  have := hG i j h
  cases hi : side i <;> cases hj : side j <;> (simp_all; try ring)

open Classical in
/-- `K_{4,4}` with any radii: 16 contacts on 8 points, and the points are distinct if the radii are positive and distinct. -/
theorem question_5_5 (r : Fin 4 ⊕ Fin 4 → ℝ) (h0 : ∀ i, 0 < r i) (hr : Function.Injective r) :
    ∃ p : Fin 4 ⊕ Fin 4 → ℝ × ℝ, Function.Injective p ∧
      (∀ i j, (completeBipartiteGraph (Fin 4) (Fin 4)).Adj i j → ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2 = (r i + r j) ^ 2) ∧
      -- twice the number of edges is 32 > 2 * 13
      (Finset.univ.filter fun x : (Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4) => (completeBipartiteGraph (Fin 4) (Fin 4)).Adj x.1 x.2).card = 2 * 16 := by
  refine ⟨fun i => (if i.isLeft then r i else -r i, 0), ?_, ?_, ?_⟩
  · intro i j h
    have := congrArg Prod.fst h
    have a := h0 i; have b := h0 j
    cases hi : i.isLeft <;> cases hj : j.isLeft <;> simp [hi, hj] at this
    · exact hr this
    · linarith
    · linarith
    · exact hr this
  · rintro (i | i) (j | j) h <;> simp at h ⊢ <;> ring
  · simp only [completeBipartiteGraph_adj]; decide +kernel

#print axioms bipartite
#print axioms question_5_5
end DiskContacts
