import Mathlib

/-!
Combinatorial lemmas for "Fair necklace splitting with valued beads" (see the note in the parent folder).
What is checked here: the two purely combinatorial steps, for every number of thieves (Lemma `block_lemma`)
and the choice of level for two thieves (`flip_step`, `level_of_walk`).
What is NOT checked here: the topological part (Dold's theorem and the construction of the maps).
-/

open Finset

namespace NecklaceLemmas

variable {β : Type*}

/-- total value of a bundle -/
def val (v : β → ℝ) (B : Finset β) : ℝ := ∑ x ∈ B, v x

lemma val_mono {v : β → ℝ} (hv : ∀ x, 0 ≤ v x) {A B : Finset β} (h : A ⊆ B) : val v A ≤ val v B :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hv x)

/-- `B` (one bundle per thief) is envy-free up to one bead. -/
def EF1 [DecidableEq β] {T : Type*} (v : β → ℝ) (B : T → Finset β) : Prop :=
  ∀ i j, val v (B j) ≤ val v (B i) ∨ ∃ z ∈ B j, val v ((B j).erase z) ≤ val v (B i)

/-- Block lemma. `B s` are splittings, `low j` is a cheapest possible bundle of thief `j`.
If in every splitting the bundles contain together fewer than `|T|` beads outside the cheapest bundles,
and every thief is the strictly poorest one in some splitting, then some splitting is EF1. -/
theorem block_lemma [DecidableEq β] {T S : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (v : β → ℝ) (hv : ∀ x, 0 ≤ v x) (B : S → T → Finset β) (low : T → Finset β)
    (hlow : ∀ s j, val v (low j) ≤ val v (B s j))
    (hcount : ∀ s, ∑ j, (B s j \ low j).card < Fintype.card T)
    (hpoor : ∀ j, ∃ s, ∀ i, i ≠ j → val v (B s j) < val v (B s i)) :
    ∃ s, EF1 v (B s) := by
  classical
  obtain ⟨m, -, hm⟩ := exists_max_image (univ : Finset T) (fun j => val v (low j)) univ_nonempty
  obtain ⟨s, hs⟩ := hpoor m
  refine ⟨s, ?_⟩
  -- every thief other than `m` holds at least one bead outside its cheapest bundle
  have h1 : ∀ i, i ≠ m → 1 ≤ (B s i \ low i).card := by
    intro i hi
    by_contra hc
    have h0 : B s i \ low i = ∅ := card_eq_zero.mp (by omega)
    have hsub : B s i ⊆ low i := sdiff_eq_empty_iff_subset.mp h0
    have := val_mono hv hsub
    have := hs i hi
    have := hlow s m
    have := hm i (mem_univ i)
    linarith
  -- hence exactly one
  have h2 : ∀ i, i ≠ m → (B s i \ low i).card = 1 := by
    intro i hi
    by_contra hc
    have hge : 2 ≤ (B s i \ low i).card := by have := h1 i hi; omega
    have hle : Fintype.card T ≤ ∑ j, (B s j \ low j).card := by
      have e1 : ∑ j ∈ univ.erase m, (1 + if j = i then 1 else 0) ≤ ∑ j ∈ univ.erase m, (B s j \ low j).card := by
        refine sum_le_sum ?_
        intro j hj
        have hjm : j ≠ m := ne_of_mem_erase hj
        by_cases hji : j = i
        · subst hji; simpa using hge
        · simpa [hji] using h1 j hjm
      have e2 : ∑ j ∈ univ.erase m, (1 + if j = i then 1 else 0) = Fintype.card T := by
        rw [sum_add_distrib, sum_ite_eq' (univ.erase m) i]
        have hmem : i ∈ univ.erase m := mem_erase.mpr ⟨hi, mem_univ i⟩
        have hpos : 0 < Fintype.card T := Fintype.card_pos
        simp only [hmem, if_true, sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ m), card_univ]
        omega
      calc Fintype.card T = _ := e2.symm
        _ ≤ _ := e1
        _ ≤ _ := sum_le_sum_of_subset (erase_subset m univ)
    exact absurd (hcount s) (not_lt.mpr hle)
  -- the poorest bundle is that of `m`
  have hmin : ∀ i, val v (B s m) ≤ val v (B s i) := by
    intro i
    by_cases hi : i = m
    · subst hi; exact le_rfl
    · exact (hs i hi).le
  intro i j
  by_cases hj : j = m
  · subst hj; exact Or.inl (hmin i)
  · right
    obtain ⟨z, hz⟩ := card_eq_one.mp (h2 j hj)
    have hzB : z ∈ B s j := (mem_sdiff.mp (hz ▸ mem_singleton_self z : z ∈ B s j \ low j)).1
    refine ⟨z, hzB, ?_⟩
    have hsub : (B s j).erase z ⊆ low j := by
      intro x hx
      by_contra hxl
      have hx' : x ∈ B s j \ low j := mem_sdiff.mpr ⟨mem_of_mem_erase hx, hxl⟩
      rw [hz, mem_singleton] at hx'
      exact (ne_of_mem_erase hx) hx'
    have a1 := val_mono hv hsub
    have a2 := hm j (mem_univ j)
    have a3 := hlow s m
    have a4 := hmin i
    linarith

/-! ### Two thieves: the level `(V - M)/2` -/

/-- Data of a flip. The two bisections are `(d + x, e + y)` and `(d + y, e + x)`, where `d, e` are the values of the common parts,
`p, q` the largest beads of the common parts, and `x, y` the values of the exchanged beads.
`L` is the level `(V - M)/2`, `V` the total value and `M` the largest bead. If the first bundle is "too high" before the flip
(its value without its top bead exceeds the level, or the other bundle is below the level),
then the second bundle is not "too high" after the flip. -/
theorem flip_step (d e p q x y V M L : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hV : V = d + e + x + y) (hM : M = max (max p q) (max x y)) (hL : L = (V - M) / 2)
    (h1 : L < d + x - max p x ∨ e + y < L) : ¬ (L < e + x - max q x ∨ d + y < L) := by
  have a1 : p ≤ max p x := le_max_left _ _
  have a2 : x ≤ max p x := le_max_right _ _
  have a3 : q ≤ max q x := le_max_left _ _
  have a4 : x ≤ max q x := le_max_right _ _
  have a5 : x ≤ M := by rw [hM]; exact le_max_of_le_right (le_max_left _ _)
  have a6 : M ≤ y + max p x + max q x - x := by
    rw [hM]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  rintro (h2 | h2) <;> rcases h1 with h1 | h1 <;> linarith

/-- A walk whose first state is "first bundle too high" and whose last state is "second bundle too high" contains a state which is
neither, if no single step leads from the first kind to the second kind. -/
theorem level_of_walk (n : ℕ) (A C : ℕ → Prop) (h0 : A 0) (hn : C n) (hAC : ∀ i, ¬ (A i ∧ C i))
    (hstep : ∀ i, i < n → A i → ¬ C (i + 1)) : ∃ i ≤ n, ¬ A i ∧ ¬ C i := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ i, i ≤ n → A i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      by_contra hA
      exact hstep i (by omega) (ih (by omega)) (hcon (i + 1) hi hA)
  exact hAC n ⟨key n le_rfl, hn⟩

#print axioms block_lemma
#print axioms flip_step
#print axioms level_of_walk

end NecklaceLemmas
