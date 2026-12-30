import Mathlib

/-! # Words for hexagonal tilings (Levine–Pegden–Smart, arXiv 1309.3267, Conjecture 1.4)

The combinatorial core of the manuscript `hexagonal_tilings`.  The turns of the boundary of a tile with
90° symmetry form a periodic word with three junctions; three words are antisymmetric.

* `triangle`     : no solution if the largest gap is smaller than the sum of the two others
* `reduce_iff`, `reduce_form` : if it is larger, the word of the largest gap is determined by the solution with
                   that gap replaced by its difference with the sum of the others
* `K_step`, `K_descartes`, `det_one` : the matrix identities that turn this algorithm into the generation of the circles

Not checked here: the topology (that a tiling has six boundary arcs), and Theorem 1.3 of the paper.
-/

namespace HexagonalWords

/-- Gaps of lengths `g, h, k`; junctions at `0, g, g + h`; `τ` has period `g + h + k`.  The three rules say that `τ`
is antisymmetric on the complement of each gap.  If `h, k ≤ g < h + k`, then the junction values are not `1, 1, 0` in
any order. -/
theorem triangle (g h k : ℤ) (hh : 1 ≤ h) (_hk : 1 ≤ k) (hgh : h ≤ g) (hgk : k ≤ g) (hlt : g < h + k)
    (τ : ℤ → ℤ) (per : ∀ n, τ (n + (g + h + k)) = τ n)
    (r1 : ∀ n, g < n → n < g + h + k → τ (g - n) = -τ n)
    (r2 : ∀ n, g + h < n → n < g + h + k + g → τ (2 * g + h - n) = -τ n)
    (r3 : ∀ n, 0 < n → n < g + h → τ (g + h - n) = -τ n) :
    ¬ ((τ 0 = 1 ∧ τ g = 1 ∧ τ (g + h) = 0) ∨ (τ 0 = 1 ∧ τ g = 0 ∧ τ (g + h) = 1) ∨
       (τ 0 = 0 ∧ τ g = 1 ∧ τ (g + h) = 1)) := by
  have e1 : τ (g - k) = -τ 0 := by
    have h1 := r2 (g + h + k) (by omega) (by omega)
    have h2 := per 0
    rw [show 2 * g + h - (g + h + k) = g - k by ring] at h1
    rw [zero_add] at h2; rw [h1, h2]
  have e2 : τ h = -τ g := by
    have h1 := r3 g (by omega) (by omega)
    rwa [show g + h - g = h by ring] at h1
  have e3 : τ (g + k) = -τ (g + h) := by
    have h1 := r1 (g + h) (by omega) (by omega)
    have h2 := per (-h)
    rw [show g - (g + h) = -h by ring] at h1
    rw [show -h + (g + h + k) = g + k by ring] at h2; rw [h2, h1]
  have e4 : k < g → τ (h + k) = τ 0 := by
    intro hkg
    have h1 := r3 (g - k) (by omega) (by omega)
    rw [show g + h - (g - k) = h + k by ring, e1] at h1; omega
  have e5 : h < g → τ (2 * g) = τ g := by
    intro hhg
    have h1 := r2 (g + h + k + h) (by omega) (by omega)
    have h2 := per h
    have h3 := per (2 * g + h - (g + h + k + h))
    rw [show 2 * g + h - (g + h + k + h) + (g + h + k) = 2 * g by ring] at h3
    rw [show h + (g + h + k) = g + h + k + h by ring] at h2
    rw [h3, h1, h2, e2]; ring
  have e6 : τ (h + k) = -τ (2 * g) := by
    have h1 := r1 (2 * g) (by omega) (by omega)
    have h2 := per (-g)
    rw [show g - 2 * g = -g by ring] at h1
    rw [show -g + (g + h + k) = h + k by ring] at h2; rw [h2, h1]
  rcases lt_or_eq_of_le hgh with h1 | h1 <;> rcases lt_or_eq_of_le hgk with h2 | h2
  · have := e4 h2; have := e5 h1; omega
  · subst h2; have := e5 h1
    rw [sub_self] at e1; rw [show k + k = 2 * k by ring] at e3; omega
  · subst h1; have := e4 h2; omega
  · subst h1; subst h2
    rw [sub_self] at e1; omega

section Words
open List

/-- reverse a word and change all signs -/
def nr (w : List ℤ) : List ℤ := (w.map (fun a => -a)).reverse

@[simp] lemma nr_append (a b : List ℤ) : nr (a ++ b) = nr b ++ nr a := by simp [nr]
@[simp] lemma nr_nr (a : List ℤ) : nr (nr a) = a := by simp [nr]
@[simp] lemma nr_single (a : ℤ) : nr [a] = [-a] := by simp [nr]
@[simp] lemma nr_length (a : List ℤ) : (nr a).length = a.length := by simp [nr]

/-- antisymmetric words -/
def Anti (w : List ℤ) : Prop := w = nr w

/-- the word of the enlarged gap -/
def big (α β : ℤ) (H K G' : List ℤ) : List ℤ := nr H ++ [-β] ++ nr G' ++ [-α] ++ nr K

/-- the enlarged word solves the three conditions if and only if the small word does -/
theorem reduce_iff (α β γ : ℤ) (H K G' : List ℤ) :
    (Anti (big α β H K G' ++ [β] ++ H) ∧ Anti (H ++ [γ] ++ K) ∧ Anti (K ++ [α] ++ big α β H K G')) ↔
    (Anti (G' ++ [β] ++ H) ∧ Anti (H ++ [γ] ++ K) ∧ Anti (K ++ [α] ++ G')) := by
  have h1 : Anti (big α β H K G' ++ [β] ++ H) ↔ Anti (K ++ [α] ++ G') := by
    unfold Anti big
    simp only [nr_append, nr_nr, nr_single, neg_neg, append_assoc]
    constructor
    · intro h
      have h2 := append_cancel_left (append_cancel_left h)
      have h3 : (nr G' ++ ([-α] ++ nr K)) ++ ([β] ++ H) = (K ++ ([α] ++ G')) ++ ([β] ++ H) := by
        simpa only [append_assoc] using h2
      exact (append_cancel_right h3).symm
    · intro h
      have h3 : (nr G' ++ ([-α] ++ nr K)) ++ ([β] ++ H) = (K ++ ([α] ++ G')) ++ ([β] ++ H) := by rw [← h]
      simp only [append_assoc] at h3 ⊢
      rw [h3]
  have h2 : Anti (K ++ [α] ++ big α β H K G') ↔ Anti (G' ++ [β] ++ H) := by
    unfold Anti big
    simp only [nr_append, nr_nr, nr_single, neg_neg, append_assoc]
    constructor
    · intro h
      have h2 := append_cancel_left (append_cancel_left h)
      have h3 : (nr H ++ ([-β] ++ nr G')) ++ ([-α] ++ nr K) = (G' ++ ([β] ++ H)) ++ ([-α] ++ nr K) := by
        simpa only [append_assoc] using h2
      exact (append_cancel_right h3).symm
    · intro h
      have h3 : (nr H ++ ([-β] ++ nr G')) ++ ([-α] ++ nr K) = (G' ++ ([β] ++ H)) ++ ([-α] ++ nr K) := by rw [← h]
      simp only [append_assoc] at h3 ⊢
      rw [h3]
  rw [h1, h2]; tauto

/-- every solution with a gap that is longer than the two others together has this form -/
theorem reduce_form (α β : ℤ) (G H K : List ℤ) (hlen : H.length + K.length + 2 ≤ G.length)
    (h1 : Anti (G ++ [β] ++ H)) (h2 : Anti (K ++ [α] ++ G)) : ∃ G', G = big α β H K G' := by
  unfold Anti at h1 h2
  simp only [nr_append, nr_single, append_assoc] at h1 h2
  have p1 : nr H ++ [-β] <+: G := by
    refine prefix_of_prefix_length_le (l₃ := G ++ ([β] ++ H)) ?_ (prefix_append _ _) (by simp; omega)
    rw [h1, ← append_assoc]; exact prefix_append _ _
  have p2 : [-α] ++ nr K <:+ G := by
    refine suffix_of_suffix_length_le (l₃ := K ++ ([α] ++ G)) ?_ ?_ (by simp; omega)
    · rw [h2]; exact suffix_append _ _
    · rw [← append_assoc]; exact suffix_append _ _
  obtain ⟨V, hV⟩ := p1
  have p3 : [-α] ++ nr K <:+ V := by
    refine suffix_of_suffix_length_le p2 ⟨_, hV⟩ ?_
    have := congrArg length hV
    simp at this ⊢; omega
  obtain ⟨U, hU⟩ := p3
  refine ⟨nr U, ?_⟩
  rw [big, nr_nr, ← hV, ← hU]
  simp only [append_assoc]

end Words

section Matrices
open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) GaussianInt

def i : GaussianInt := ⟨0, 1⟩
def Mx : M2 := !![-i, -2 * i; 1, 2 + i]
def My : M2 := !![1 + i, -1; -1, 1 - i]
def Mz : M2 := !![2 - i, 1; 2 * i, i]
/-- the inverses -/
def Nx : M2 := !![2 + i, 2 * i; -1, -i]
def Ny : M2 := !![1 - i, 1; 1, 1 + i]
def Nz : M2 := !![i, -1; -2 * i, 2 - i]
def Ω : M2 := !![0, 1; -1, 0]
/-- `K M = M* Ω M`; the curvature coordinates of the circle of `M (m, μ)` are linear in `K M` -/
def K (M : M2) : M2 := Mᴴ * Ω * M

theorem inverses : Mx * Nx = 1 ∧ My * Ny = 1 ∧ Mz * Nz = 1 := by decide
theorem det_one : Mx.det = 1 ∧ My.det = 1 ∧ Mz.det = 1 := by
  simp only [Matrix.det_fin_two]; decide

set_option maxHeartbeats 4000000 in
/-- a move does not change the circles belonging to the two other entries -/
theorem K_step : K (Ny * Mx) = K Ny ∧ K (Nz * Mx) = K Nz ∧ K (Nx * My) = K Nx ∧ K (Nz * My) = K Nz ∧
    K (Nx * Mz) = K Nx ∧ K (Ny * Mz) = K Ny :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- the linear relation of the extended Descartes theorem -/
theorem K_descartes : K Mx + K Nx = 2 • (Ω + K Ny + K Nz) ∧ K My + K Ny = 2 • (Ω + K Nx + K Nz) ∧
    K Mz + K Nz = 2 • (Ω + K Nx + K Ny) := by decide

end Matrices
end HexagonalWords

#print axioms HexagonalWords.triangle
#print axioms HexagonalWords.reduce_iff
#print axioms HexagonalWords.reduce_form
#print axioms HexagonalWords.K_step
#print axioms HexagonalWords.K_descartes
