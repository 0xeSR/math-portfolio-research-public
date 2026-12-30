import Mathlib
open Finset

/-! Q5 (deficit question of Fan–Gilbert–Raichel–Sonthalia–Van Buskirk).
Part 1: a potential lemma. If every edge weighs at least the change of a potential `φ` along it, every walk
weighs at least the net change, and equality forces every step to be tight and increasing. With heavy edges
having slack exactly 1 and light edges slack 0, every broken cycle (positive deficit) has deficit exactly 1,
its heaviest edge is heavy, and the rest of the cycle is a tight monotone walk.
Part 2: the hitting-set equivalence behind the reduction from directed multicut. -/
namespace Gilbert.Q5

section Potential
variable {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℤ) (φ : V → ℤ)

def wt {x y : V} (p : G.Walk x y) : ℤ := (p.edges.map w).sum

variable {w φ}

theorem wt_ge (hw : ∀ x y, G.Adj x y → |φ y - φ x| ≤ w s(x, y)) :
    ∀ {x y : V} (p : G.Walk x y), |φ y - φ x| ≤ wt w p
  | _, _, .nil => by simp [wt]
  | x, y, .cons (v := z) h p => by
    have h1 := hw x z h
    have h2 := wt_ge hw p
    have : wt w (SimpleGraph.Walk.cons h p) = w s(x, z) + wt w p := by
      simp [wt, SimpleGraph.Walk.edges_cons]
    rw [this]
    calc |φ y - φ x| = |(φ z - φ x) + (φ y - φ z)| := by ring_nf
      _ ≤ |φ z - φ x| + |φ y - φ z| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2

/-- Equality forces every dart to be tight and increasing. -/
theorem tight_of_eq (hw : ∀ x y, G.Adj x y → |φ y - φ x| ≤ w s(x, y)) :
    ∀ {x y : V} (p : G.Walk x y), wt w p = φ y - φ x →
      ∀ d ∈ p.darts, w d.edge = φ d.snd - φ d.fst
  | _, _, .nil, _ => by simp
  | x, y, .cons (v := z) h p, he => by
    have h1 : φ z - φ x ≤ w s(x, z) := (le_abs_self _).trans (hw x z h)
    have h2 : φ y - φ z ≤ wt w p := (le_abs_self _).trans (wt_ge hw p)
    have hsum : wt w (SimpleGraph.Walk.cons h p) = w s(x, z) + wt w p := by
      simp [wt, SimpleGraph.Walk.edges_cons]
    rw [hsum] at he
    have e1 : w s(x, z) = φ z - φ x := by linarith
    have e2 : wt w p = φ y - φ z := by linarith
    intro d hd
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · simpa using e1
    · exact tight_of_eq hw p e2 d hd

/-- **Deficit classification.** `H` is the set of heavy edges: slack exactly 1; all other edges are tight.
Let a cycle consist of the edge `s(a,b)` and a walk `Q` from `a` to `b`, with `φ a ≤ φ b`. If its deficit
`w s(a,b) − wt Q` is positive, then it equals 1, `s(a,b)` is heavy, and every dart of `Q` is tight,
increasing and light. -/
theorem broken_classification (H : Set (Sym2 V))
    (hH : ∀ x y, G.Adj x y → s(x, y) ∈ H → w s(x, y) = |φ y - φ x| + 1)
    (hL : ∀ x y, G.Adj x y → s(x, y) ∉ H → w s(x, y) = |φ y - φ x|)
    {a b : V} (hab : G.Adj a b) (hφ : φ a ≤ φ b) (Q : G.Walk a b)
    (hpos : 0 < w s(a, b) - wt w Q) :
    w s(a, b) - wt w Q = 1 ∧ s(a, b) ∈ H ∧
      ∀ d ∈ Q.darts, w d.edge = φ d.snd - φ d.fst ∧ d.edge ∉ H := by
  have hw : ∀ x y, G.Adj x y → |φ y - φ x| ≤ w s(x, y) := by
    intro x y hxy
    by_cases hx : s(x, y) ∈ H
    · rw [hH x y hxy hx]; linarith
    · rw [hL x y hxy hx]
  have hQ := wt_ge hw Q
  have habs : |φ b - φ a| = φ b - φ a := abs_of_nonneg (by linarith)
  have hin : s(a, b) ∈ H := by
    by_contra hn
    rw [hL a b hab hn] at hpos; linarith
  rw [hH a b hab hin] at hpos ⊢
  have heq : wt w Q = φ b - φ a := by rw [habs] at hpos hQ; linarith
  refine ⟨by rw [heq, habs]; ring, hin, fun d hd => ⟨tight_of_eq hw Q heq d hd, ?_⟩⟩
  intro hdH
  have t := tight_of_eq hw Q heq d hd
  have hd' : G.Adj d.fst d.snd := d.adj
  have := hH d.fst d.snd hd' (by simpa [SimpleGraph.Dart.edge] using hdH)
  have hedge : d.edge = s(d.fst, d.snd) := rfl
  rw [hedge] at t
  have : |φ d.snd - φ d.fst| + 1 = φ d.snd - φ d.fst := by rw [← this]; exact t
  linarith [le_abs_self (φ d.snd - φ d.fst)]

end Potential

section SetSystem
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] (M : ℕ)

/-- Ground set: arcs, and three private edges `a_ij s_i`, `t_i b_ij`, `a_ij b_ij` per pair `i`, copy `j`. -/
abbrev El (α ι : Type*) (M : ℕ) := α ⊕ (ι × Fin M × Fin 3)

/-- The broken cycle made of the path `P` (a set of arcs) and copy `j` of pair `i`. -/
def cyc (P : Finset α) (i : ι) (j : Fin M) : Finset (El α ι M) :=
  P.map Function.Embedding.inl ∪ (univ : Finset (Fin 3)).image (fun r => Sum.inr (i, j, r))

def IsMulticut (Paths : ι → Finset (Finset α)) (F : Finset α) : Prop :=
  ∀ i, ∀ P ∈ Paths i, ∃ a ∈ F, a ∈ P

def IsHit (Paths : ι → Finset (Finset α)) (S : Finset (El α ι M)) : Prop :=
  ∀ i, ∀ P ∈ Paths i, ∀ j : Fin M, ∃ x ∈ S, x ∈ cyc M P i j

variable {M}

theorem hit_of_multicut (Paths : ι → Finset (Finset α)) (F : Finset α) (hF : IsMulticut Paths F) :
    IsHit M Paths (F.map (Function.Embedding.inl : α ↪ El α ι M)) ∧
      (F.map (Function.Embedding.inl : α ↪ El α ι M)).card = F.card := by
  refine ⟨fun i P hP j => ?_, card_map _⟩
  obtain ⟨a, haF, haP⟩ := hF i P hP
  exact ⟨Sum.inl a, mem_map_of_mem _ haF, mem_union_left _ (mem_map_of_mem _ haP)⟩

/-- **Conversion.** With more copies than arcs, every hitting set of the broken cycles yields a multicut of at
most the same size. -/
theorem multicut_of_hit (Paths : ι → Finset (Finset α)) (A : Finset α)
    (hA : ∀ i, ∀ P ∈ Paths i, P ⊆ A) (hne : ∀ i, ∀ P ∈ Paths i, P.Nonempty) (hM : A.card < M)
    (S : Finset (El α ι M)) (hS : IsHit M Paths S) : ∃ F, IsMulticut Paths F ∧ F.card ≤ S.card := by
  classical
  set F0 := A.filter (fun a => (Sum.inl a : El α ι M) ∈ S)
  by_cases h : IsMulticut Paths F0
  · refine ⟨F0, h, ?_⟩
    calc F0.card = (F0.map (Function.Embedding.inl : α ↪ El α ι M)).card := (card_map _).symm
      _ ≤ S.card := card_le_card (by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
          exact (mem_filter.mp ha).2)
  · simp only [IsMulticut, not_forall, not_exists, not_and] at h
    obtain ⟨i, P, hP, hmiss⟩ := h
    have key : ∀ j : Fin M, ∃ r : Fin 3, (Sum.inr (i, j, r) : El α ι M) ∈ S := by
      intro j
      obtain ⟨x, hxS, hx⟩ := hS i P hP j
      simp only [cyc, mem_union, mem_map, mem_image, mem_univ, true_and,
        Function.Embedding.inl_apply] at hx
      rcases hx with ⟨a, haP, rfl⟩ | ⟨r, rfl⟩
      · exact absurd haP (hmiss a (mem_filter.mpr ⟨hA i P hP haP, hxS⟩))
      · exact ⟨r, hxS⟩
    choose r hr using key
    have hcard : (univ : Finset (Fin M)).card ≤ S.card :=
      card_le_card_of_injOn (fun j => (Sum.inr (i, j, r j) : El α ι M))
        (fun j _ => by simpa using hr j)
        (by
          intro j1 _ j2 _ hj
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hj
          exact hj.2.1)
    refine ⟨A, fun i' P' hP' => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hne i' P' hP'
      exact ⟨a, hA i' P' hP' ha, ha⟩
    · simp only [card_univ, Fintype.card_fin] at hcard; omega

end SetSystem
end Gilbert.Q5

#print axioms Gilbert.Q5.broken_classification
#print axioms Gilbert.Q5.multicut_of_hit
#print axioms Gilbert.Q5.hit_of_multicut
