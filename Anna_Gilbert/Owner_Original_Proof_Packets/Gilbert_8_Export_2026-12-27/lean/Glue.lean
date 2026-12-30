import Mathlib
open Finset

/-! The gluing step of the treewidth-two interval algorithm (interval_repair.md §1): two pseudometrics on
finite sets A and B that agree on a nonempty overlap A ∩ B extend to one pseudometric on A ∪ B, equal
to dA on A and to dB on B. Cross distances go through the overlap. This gives both combination rules:
parallel (overlap = the two terminals) and series (glue each child to the terminal triangle). -/
namespace Gilbert.Glue
variable {V : Type*} [DecidableEq V]

/-- `d` is a pseudometric on the finite set `S`. -/
structure PM (S : Finset V) (d : V → V → ℝ) : Prop where
  zero : ∀ x ∈ S, d x x = 0
  symm : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x
  tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ d x y + d y z

variable (A B : Finset V) (dA dB : V → V → ℝ)

/-- Side distance: `dA` on pairs inside `A`, otherwise `dB`. -/
noncomputable def s (x y : V) : ℝ := if x ∈ A ∧ y ∈ A then dA x y else dB x y

/-- The glued distance. -/
noncomputable def glue (hK : (A ∩ B).Nonempty) (x y : V) : ℝ :=
  if (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) then s A dA dB x y
  else (A ∩ B).inf' hK (fun k => s A dA dB x k + s A dA dB k y)

variable {A B dA dB}
variable (hA : PM A dA) (hB : PM B dB)
  (hag : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, dA x y = dB x y)
include hA hB hag

lemma s_A {x y : V} (hx : x ∈ A) (hy : y ∈ A) : s A dA dB x y = dA x y := by simp [s, hx, hy]

lemma s_B {x y : V} (hx : x ∈ B) (hy : y ∈ B) : s A dA dB x y = dB x y := by
  unfold s; split_ifs with h
  · exact hag x (mem_inter.2 ⟨h.1, hx⟩) y (mem_inter.2 ⟨h.2, hy⟩)
  · rfl

lemma s_tri {x y z : V} (h : (x ∈ A ∧ y ∈ A ∧ z ∈ A) ∨ (x ∈ B ∧ y ∈ B ∧ z ∈ B)) :
    s A dA dB x z ≤ s A dA dB x y + s A dA dB y z := by
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · rw [s_A hA hB hag hx hz, s_A hA hB hag hx hy, s_A hA hB hag hy hz]; exact hA.tri x hx y hy z hz
  · rw [s_B hA hB hag hx hz, s_B hA hB hag hx hy, s_B hA hB hag hy hz]; exact hB.tri x hx y hy z hz

lemma s_symm {x y : V} (h : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    s A dA dB x y = s A dA dB y x := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [s_A hA hB hag hx hy, s_A hA hB hag hy hx]; exact hA.symm x hx y hy
  · rw [s_B hA hB hag hx hy, s_B hA hB hag hy hx]; exact hB.symm x hx y hy

lemma glue_same (hK : (A ∩ B).Nonempty) {x y : V} (h : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    glue A B dA dB hK x y = s A dA dB x y := by simp [glue, h]

/-- Any route through one overlap point bounds the glued distance. -/
lemma glue_le (hK : (A ∩ B).Nonempty) {x y k : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B)
    (hk : k ∈ A ∩ B) : glue A B dA dB hK x y ≤ s A dA dB x k + s A dA dB k y := by
  have hkA := (mem_inter.1 hk).1; have hkB := (mem_inter.1 hk).2
  unfold glue; split_ifs with h
  · apply s_tri hA hB hag
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, hkA, h2⟩
    · exact Or.inr ⟨h1, hkB, h2⟩
  · exact inf'_le _ hk

/-- The glued distance is a side distance, or is realized through one overlap point. -/
lemma glue_cases (hK : (A ∩ B).Nonempty) (x y : V) :
    (((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) ∧ glue A B dA dB hK x y = s A dA dB x y) ∨
      ∃ k ∈ A ∩ B, glue A B dA dB hK x y = s A dA dB x k + s A dA dB k y := by
  by_cases h : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)
  · exact Or.inl ⟨h, glue_same hA hB hag hK h⟩
  · right
    obtain ⟨k, hk, he⟩ := exists_mem_eq_inf' hK (fun k => s A dA dB x k + s A dA dB k y)
    exact ⟨k, hk, by simp only [glue, if_neg h]; exact he⟩

lemma side3 {u k w : V} (hu : u ∈ A ∪ B) (hk : k ∈ A ∩ B) (hw : w ∈ A ∪ B)
    (h : (u ∈ A ∧ w ∈ A) ∨ (u ∈ B ∧ w ∈ B)) :
    (u ∈ A ∧ k ∈ A ∧ w ∈ A) ∨ (u ∈ B ∧ k ∈ B ∧ w ∈ B) := by
  have := mem_inter.1 hk
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, this.1, b⟩
  · exact Or.inr ⟨a, this.2, b⟩

lemma side_k {u k : V} (hu : u ∈ A ∪ B) (hk : k ∈ A ∩ B) :
    (u ∈ A ∧ k ∈ A) ∨ (u ∈ B ∧ k ∈ B) := by
  have := mem_inter.1 hk
  rcases mem_union.1 hu with h | h
  · exact Or.inl ⟨h, this.1⟩
  · exact Or.inr ⟨h, this.2⟩

lemma tri_kk {k1 k2 u : V} (hk1 : k1 ∈ A ∩ B) (hk2 : k2 ∈ A ∩ B) (hu : u ∈ A ∪ B) :
    s A dA dB k1 k2 ≤ s A dA dB k1 u + s A dA dB u k2 := by
  apply s_tri hA hB hag
  have a := mem_inter.1 hk1; have b := mem_inter.1 hk2
  rcases mem_union.1 hu with h | h
  · exact Or.inl ⟨a.1, h, b.1⟩
  · exact Or.inr ⟨a.2, h, b.2⟩

theorem glue_tri (hK : (A ∩ B).Nonempty) {x y z : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B)
    (hz : z ∈ A ∪ B) :
    glue A B dA dB hK x z ≤ glue A B dA dB hK x y + glue A B dA dB hK y z := by
  rcases glue_cases hA hB hag hK x y with ⟨sxy, exy⟩ | ⟨k1, hk1, exy⟩ <;>
    rcases glue_cases hA hB hag hK y z with ⟨syz, eyz⟩ | ⟨k2, hk2, eyz⟩ <;> rw [exy, eyz]
  · -- both legs inside a side
    by_cases hyK : y ∈ A ∩ B
    · exact glue_le hA hB hag hK hx hz hyK
    · have hall : (x ∈ A ∧ z ∈ A) ∨ (x ∈ B ∧ z ∈ B) := by
        simp only [mem_inter, not_and_or] at hyK
        rcases sxy with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases syz with ⟨c, d⟩ | ⟨c, d⟩ <;> tauto
      rw [glue_same hA hB hag hK hall]
      apply s_tri hA hB hag
      simp only [mem_inter, not_and_or] at hyK
      rcases sxy with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases syz with ⟨c, d⟩ | ⟨c, d⟩ <;> tauto
  · -- first leg inside a side, second through k2
    have h1 := glue_le hA hB hag hK hx hz hk2
    have h2 : s A dA dB x k2 ≤ s A dA dB x y + s A dA dB y k2 := by
      apply s_tri hA hB hag
      have := mem_inter.1 hk2
      rcases sxy with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b, this.1⟩
      · exact Or.inr ⟨a, b, this.2⟩
    linarith
  · -- first leg through k1, second inside a side
    have h1 := glue_le hA hB hag hK hx hz hk1
    have h2 : s A dA dB k1 z ≤ s A dA dB k1 y + s A dA dB y z := by
      apply s_tri hA hB hag
      have := mem_inter.1 hk1
      rcases syz with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨this.1, a, b⟩
      · exact Or.inr ⟨this.2, a, b⟩
    linarith
  · -- both legs through the overlap
    have h1 := glue_le hA hB hag hK hx hz hk1
    have h2 : s A dA dB k1 z ≤ s A dA dB k1 k2 + s A dA dB k2 z := by
      apply s_tri hA hB hag
      have a := mem_inter.1 hk1; have b := mem_inter.1 hk2
      rcases mem_union.1 hz with h | h
      · exact Or.inl ⟨a.1, b.1, h⟩
      · exact Or.inr ⟨a.2, b.2, h⟩
    have h3 := tri_kk hA hB hag hk1 hk2 hy
    linarith

/-- **Gluing lemma.** -/
theorem glue_PM (hK : (A ∩ B).Nonempty) : PM (A ∪ B) (glue A B dA dB hK) ∧
    (∀ x ∈ A, ∀ y ∈ A, glue A B dA dB hK x y = dA x y) ∧
    (∀ x ∈ B, ∀ y ∈ B, glue A B dA dB hK x y = dB x y) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases mem_union.1 hx with h | h
    · rw [glue_same hA hB hag hK (Or.inl ⟨h, h⟩), s_A hA hB hag h h]; exact hA.zero x h
    · rw [glue_same hA hB hag hK (Or.inr ⟨h, h⟩), s_B hA hB hag h h]; exact hB.zero x h
  · intro x hx y hy
    by_cases h : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)
    · have h' : (y ∈ A ∧ x ∈ A) ∨ (y ∈ B ∧ x ∈ B) := by tauto
      rw [glue_same hA hB hag hK h, glue_same hA hB hag hK h']; exact s_symm hA hB hag h
    · have h' : ¬((y ∈ A ∧ x ∈ A) ∨ (y ∈ B ∧ x ∈ B)) := by tauto
      simp only [glue, if_neg h, if_neg h']
      apply inf'_congr hK rfl
      intro k hk
      rw [s_symm hA hB hag (side_k hA hB hag hx hk), s_symm hA hB hag (side_k hA hB hag hy hk)]
      ring
  · intro x hx y hy z hz; exact glue_tri hA hB hag hK hx hy hz
  · intro x hx y hy; rw [glue_same hA hB hag hK (Or.inl ⟨hx, hy⟩), s_A hA hB hag hx hy]
  · intro x hx y hy; rw [glue_same hA hB hag hK (Or.inr ⟨hx, hy⟩), s_B hA hB hag hx hy]

end Gilbert.Glue

#print axioms Gilbert.Glue.glue_PM
