import Mathlib
/-! Q2. One-point extension, grouping of signed coordinates, and the strict
minimum step. The bounds on possible offsets and the trace hypotheses are
separate mathematical claims. -/
namespace Gilbert.Boundary
open Finset

/-- An interval-constrained extension of a finite pseudometric exists iff
the pairwise tests succeed. l and u are finite here. -/
theorem extend {I : Type*} [Fintype I] [Nonempty I]
    (d : I → I → ℝ) (l u : I → ℝ)
    (symm : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (tri : ∀ i j k, d i k ≤ d i j + d j k) (lo : ∀ i, 0 ≤ l i) :
    (∃ x : I → ℝ, (∀ i, 0 ≤ x i ∧ l i ≤ x i ∧ x i ≤ u i) ∧
      ∀ i j, x i ≤ x j + d i j ∧ d i j ≤ x i + x j) ↔
    (∀ i j, l i ≤ u j + d i j ∧ d i j ≤ u i + u j) := by
  classical
  constructor
  · rintro ⟨x,h,m⟩ i j
    exact ⟨(h i).2.1.trans ((m i j).1.trans (add_le_add_right (h j).2.2 _)),
      (m i j).2.trans (add_le_add (h i).2.2 (h j).2.2)⟩
  · intro h
    have existsMin : ∀ i, ∃ j, ∀ k, u j + d i j ≤ u k + d i k := by
      intro i
      obtain ⟨j,_,hj⟩ := exists_min_image univ (fun k => u k + d i k) univ_nonempty
      exact ⟨j,fun k => hj k (mem_univ k)⟩
    choose p hp using existsMin
    refine ⟨fun i => u (p i) + d i (p i), ?_, ?_⟩
    · intro i
      exact ⟨(lo i).trans (h i (p i)).1,(h i (p i)).1,
        by simpa [diag] using hp i i⟩
    · intro i j
      constructor
      · linarith [hp i (p j),tri i j (p j)]
      · linarith [tri i (p i) j,tri (p i) (p j) j,symm (p j) j,(h (p i) (p j)).2]

/-- Strict improvement of every attaining argument, weak improvement of
the others, implies strict improvement of the finite minimum. -/
theorem strict_min {I : Type*} (f g : I → ℝ) (a b : ℝ)
    (ha : ∀ i, a ≤ f i) (hb : ∃ i, g i = b)
    (weak : ∀ i, f i ≤ g i) (strong : ∀ i, f i = a → f i < g i) : a < b := by
  obtain ⟨i,rfl⟩ := hb
  rcases (ha i).eq_or_lt with e|l
  · exact e.trans_lt (strong i e.symm)
  · exact l.trans_le (weak i)

/-- Each coordinate has a fixed value or is one shared variable plus
an offset. Infinite (disconnected) coordinates can be coded by a fixed
value after partitioning by their positions. -/
def decode {A B : Type*} (fixed : A → ℝ) (delta : B → ℝ) (z : ℝ) :
    A ⊕ B → ℝ := Sum.elim fixed (fun j => z + delta j)

theorem group_bound {A B : Type*} [Fintype A] [Fintype B]
    (P : Finset (Fin 6 → ℝ)) (fixed : A → ℝ) (delta : B → ℝ)
    (anti : ∀ p ∈ P, ∀ q ∈ P, (∀ i, p i ≤ q i) → p = q)
    (code : ∀ p ∈ P, ∃ (s : Fin 6 → A ⊕ B) (z : ℝ),
      ∀ i, p i = decode fixed delta z (s i)) :
    P.card ≤ (Fintype.card A + Fintype.card B)^6 := by
  classical
  have E : ∀ p : ↥P, ∃ (s : Fin 6 → A ⊕ B) (z : ℝ),
      ∀ i, p.val i = decode fixed delta z (s i) := fun p => code _ p.property
  choose s z hs using E
  have cmp : ∀ p q, s p = s q → z p ≤ z q → p = q := by
    intro p q e le
    apply Subtype.ext
    apply anti _ p.property _ q.property
    intro i
    rw [hs p i,hs q i,e]
    cases s q i with
    | inl => exact le_rfl
    | inr => exact add_le_add_right le _
  have inj : Function.Injective s := by
    intro p q h
    rcases le_total (z p) (z q) with l|l
    · exact cmp p q h l
    · exact (cmp q p h.symm l).symm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective s inj

/-- Each item has two disjoint short-edge choices. Hitting one per item
within the item budget forces exactly one in every pair. -/
theorem one_per_item {I : Type*} [Fintype I] (S : Finset (I × Bool))
    (hit : ∀ i, (i,true) ∈ S ∨ (i,false) ∈ S)
    (budget : S.card ≤ Fintype.card I) :
    ∀ i, (i,true) ∈ S ↔ (i,false) ∉ S := by
  classical
  have cov : S.image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    rcases hit i with a|a
    · exact mem_image.mpr ⟨_,a,rfl⟩
    · exact mem_image.mpr ⟨_,a,rfl⟩
  have eq : (S.image Prod.fst).card = S.card := by
    apply le_antisymm card_image_le
    rwa [cov,card_univ]
  have inj := card_image_iff.mp eq
  intro i
  constructor
  · intro t f
    have h : (i,true) = (i,false) := inj t f rfl
    cases h
  · exact fun h => (hit i).resolve_right h

/-- With exactly one choice per item the two global rail constraints
are equivalent to a partition. -/
theorem rails {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (w : I → ℕ) (T base : ℕ) (total : ∑ i, w i = 2*T) :
    (base + 2 * (∑ i ∈ S, w i) ≥ base + 2*T ∧
     base + 2 * (∑ i ∈ Sᶜ, w i) ≥ base + 2*T) ↔ ∑ i ∈ S, w i = T := by
  have := sum_add_sum_compl S w
  omega

end Gilbert.Boundary
#print axioms Gilbert.Boundary.extend
#print axioms Gilbert.Boundary.strict_min
#print axioms Gilbert.Boundary.group_bound
#print axioms Gilbert.Boundary.one_per_item
#print axioms Gilbert.Boundary.rails
