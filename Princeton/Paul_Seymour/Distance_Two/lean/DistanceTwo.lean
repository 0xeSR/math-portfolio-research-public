import Mathlib
/-!
# Vertices at distance two from a stable set (Scott and Seymour, Barbados 2016, Problem 19)
For every `k` there is a finite triangle-free graph `G` and a stable set `A` such that every vertex outside `A` has exactly
one neighbour in `A`, the graph induced on the complement of `A` is not `k`-colourable, and for every `X ⊆ A` the vertices
outside `A` at distance two from `X` induce a bipartite graph. So the answer to the question is no.
-/
namespace DistanceTwo
open SimpleGraph

/-- Vertices of `B`: increasing triples. -/
abbrev Tri (n : ℕ) := {v : Fin n × Fin n × Fin n // v.1 < v.2.1 ∧ v.2.1 < v.2.2}

/-- `(i,j,l)` is followed by `(j,l,m)`. -/
def Next {n : ℕ} (v w : Tri n) : Prop := v.1.2.1 = w.1.1 ∧ v.1.2.2 = w.1.2.1

/-- The adjacency relation. The left summand is `A`, the right summand is `B`. -/
def Rel {n : ℕ} : Fin n ⊕ Tri n → Fin n ⊕ Tri n → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr v => a = v.1.2.1
  | .inr v, .inl a => a = v.1.2.1
  | .inr v, .inr w => Next v w ∨ Next w v

/-- The graph of the counterexample. -/
def G (n : ℕ) : SimpleGraph (Fin n ⊕ Tri n) where
  Adj := Rel
  symm := ⟨by
    rintro (a | v) (b | w) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | v) h
    · exact h
    · rcases h with h | h <;>
        · have h1 := h.1; have h2 := v.2.1; rw [h1] at h2; exact lt_irrefl _ h2⟩

/-- `B` is the right summand, `A` the left one. -/
def A (n : ℕ) : Set (Fin n ⊕ Tri n) := Set.range Sum.inl

/-- The vertices outside `A` at distance exactly two from the set `X`. -/
def D {V : Type*} (G : SimpleGraph V) (A X : Set V) : Set V :=
  {v | v ∉ A ∧ (∀ a ∈ X, ¬ G.Adj v a) ∧ ∃ u, G.Adj v u ∧ ∃ a ∈ X, G.Adj u a}

theorem stable (n : ℕ) : ∀ a ∈ A n, ∀ b ∈ A n, ¬ (G n).Adj a b := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact h

theorem one_neighbour (n : ℕ) : ∀ v ∉ A n, ∃! a, a ∈ A n ∧ (G n).Adj v a := by
  rintro (a | v) h
  · exact absurd ⟨a, rfl⟩ h
  · refine ⟨.inl v.1.2.1, ⟨⟨_, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨b, rfl⟩, hb⟩
    exact congrArg Sum.inl hb

theorem triangle_free (n : ℕ) : (G n).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hs
  rcases a with a | ⟨⟨a1, a2, a3⟩, ha1, ha2⟩ <;> rcases b with b | ⟨⟨b1, b2, b3⟩, hb1, hb2⟩ <;>
    rcases c with c | ⟨⟨c1, c2, c3⟩, hc1, hc2⟩ <;>
    simp only [G, Rel, Next] at hab hac hbc <;> (try dsimp only at ha1 ha2) <;> (try dsimp only at hb1 hb2) <;>
    (try dsimp only at hc1 hc2) <;> clear hs <;> omega

/-- Shift graph on triples: a colouring with `k` colours forces `n ≤ 2 ^ 2 ^ k`. -/
theorem shift_bound {n k : ℕ} (c : Tri n → Fin k) (hc : ∀ v w, Next v w → c v ≠ c w) : n ≤ 2 ^ 2 ^ k := by
  classical
  -- the set of colours of triples starting with a given pair
  let S : Fin n → Fin n → Finset (Fin k) := fun i j =>
    Finset.univ.filter fun q => ∃ l, ∃ h : i < j ∧ j < l, c ⟨(i, j, l), h⟩ = q
  have hS : ∀ i j l, i < j → j < l → S i j ≠ S j l := by
    intro i j l hij hjl h
    have h1 : c ⟨(i, j, l), hij, hjl⟩ ∈ S i j := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨l, ⟨hij, hjl⟩, rfl⟩
    rw [h] at h1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    obtain ⟨m, hm, e⟩ := h1
    exact hc ⟨(i, j, l), hij, hjl⟩ ⟨(j, l, m), hm⟩ ⟨rfl, rfl⟩ e.symm
  let R : Fin n → Finset (Finset (Fin k)) := fun i => Finset.univ.filter fun s => ∃ j, i < j ∧ S i j = s
  have hR : ∀ i j, i < j → R i ≠ R j := by
    intro i j hij h
    have h1 : S i j ∈ R i := by simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨j, hij, rfl⟩
    rw [h] at h1
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    obtain ⟨l, hl, e⟩ := h1
    exact hS i j l hij hl e.symm
  have inj : Function.Injective R := by
    intro i j h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (hR i j h1)
    · exact h1
    · exact absurd h.symm (hR j i h1)
  simpa using Fintype.card_le_of_injective R inj

theorem not_colourable (k : ℕ) : ¬ ((G (2 ^ 2 ^ k + 1)).induce (A _)ᶜ).Colorable k := by
  rintro ⟨C⟩
  have := shift_bound (n := 2 ^ 2 ^ k + 1) (k := k)
    (fun v => C ⟨.inr v, by rintro ⟨a, h⟩; cases h⟩) (fun v w h => C.valid (by exact Or.inl h))
  omega

theorem bipartite (n : ℕ) (X : Set (Fin n ⊕ Tri n)) (hX : X ⊆ A n) :
    ((G n).induce (D (G n) (A n) X)).Colorable 2 := by
  classical
  -- the middle entry of a vertex of `D` is not in `X`, and one of the outer entries is
  have key : ∀ v : Tri n, Sum.inr v ∈ D (G n) (A n) X →
      (Sum.inl v.1.2.1 ∉ X) ∧ (Sum.inl v.1.1 ∈ X ∨ Sum.inl v.1.2.2 ∈ X) := by
    rintro v ⟨-, h1, u, hu, a, ha, hua⟩
    refine ⟨fun h => h1 _ h rfl, ?_⟩
    obtain ⟨a, rfl⟩ := hX ha
    rcases u with b | w
    · exact absurd hua (by exact fun h => h)
    · have e : a = w.1.2.1 := hua
      subst e
      rcases hu with h | h
      · right; rw [h.2]; exact ha
      · left; rw [← h.1]; exact ha
  let col : (D (G n) (A n) X) → Fin 2 := fun v =>
    match v.1 with
    | .inl _ => 0
    | .inr w => if Sum.inl w.1.2.2 ∈ X then 1 else 0
  have step : ∀ v w : Tri n, (hv : Sum.inr v ∈ D (G n) (A n) X) → (hw : Sum.inr w ∈ D (G n) (A n) X) → Next v w →
      (Sum.inl v.1.2.2 ∉ X) ∧ (Sum.inl w.1.2.2 ∈ X) := by
    intro v w hv hw h
    have a := key v hv; have b := key w hw
    have e1 : Sum.inl v.1.2.2 ∉ X := by rw [h.2]; exact b.1
    refine ⟨e1, b.2.resolve_left ?_⟩
    rw [← h.1]; exact a.1
  refine ⟨Coloring.mk col ?_⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  rcases v with a | v
  · exact absurd ⟨a, rfl⟩ hv.1
  rcases w with a | w
  · exact absurd ⟨a, rfl⟩ hw.1
  rcases (h : Next v w ∨ Next w v) with h | h
  · obtain ⟨a, b⟩ := step v w hv hw h
    simp [col, a, b]
  · obtain ⟨a, b⟩ := step w v hw hv h
    simp [col, a, b]

/-- The answer to Problem 19 of the 2016 list is no, even with "bipartite" in place of "bounded chromatic number". -/
theorem answer_is_no (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (A : Set V),
    G.CliqueFree 3 ∧ (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧ (∀ v ∉ A, ∃! a, a ∈ A ∧ G.Adj v a) ∧
    ¬ (G.induce Aᶜ).Colorable k ∧ ∀ X ⊆ A, (G.induce (D G A X)).Colorable 2 :=
  ⟨_, inferInstance, G (2 ^ 2 ^ k + 1), A _, triangle_free _, stable _, one_neighbour _, not_colourable k, bipartite _⟩

#print axioms answer_is_no
end DistanceTwo
