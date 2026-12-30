import Bivalued
/-! Q1, Lemma A2. Count single and doubled connectors after projecting
a cycle to the host graph. This does not assume a girth theorem. -/
namespace Gilbert.ConnectorCount
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]

omit [DecidableEq V] in
lemma two (ev : ∀ v, Even (F.degree v)) {x y : V} (h : F.Adj x y) : 2 ≤ F.degree x := by
  have p := (F.degree_pos_iff_exists_adj x).mpr ⟨y,h⟩
  obtain ⟨k,e⟩ := ev x
  omega

lemma second (ev : ∀ v, Even (F.degree v)) {x y : V} (h : F.Adj x y) :
    ∃ z, F.Adj x z ∧ z ≠ y := by
  by_contra! fail
  have sub : F.neighborFinset x ⊆ {y} := fun z hz =>
    mem_singleton.mpr (fail z ((F.mem_neighborFinset x z).mp hz))
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree,card_singleton] at le
  have := two F ev h
  omega

omit [DecidableEq V] in
lemma enough (A : Finset V) (pos : ∀ v ∈ A, 2 ≤ F.degree v) : A.card ≤ F.edgeFinset.card := by
  have l : ∑ _v ∈ A, 2 ≤ 2 * F.edgeFinset.card := by
    rw [← F.sum_degrees_eq_twice_card_edges]
    exact (sum_le_sum pos).trans (sum_le_sum_of_subset (subset_univ A))
  rw [sum_const,smul_eq_mul] at l
  omega

theorem projected (ev : ∀ v, Even (F.degree v)) (used : F.edgeFinset.Nonempty) :
    3 ≤ F.edgeFinset.card ∧
    ((∀ x y z, F.Adj x y → F.Adj y z → ¬ F.Adj z x) → 4 ≤ F.edgeFinset.card) := by
  obtain ⟨e,h⟩ := used
  induction e using Sym2.inductionOn with
  | _ x y =>
    have a : F.Adj x y := mem_edgeFinset.mp h
    obtain ⟨z,b,zy⟩ := second F ev a
    have xy := a.ne
    have xz := b.ne
    have yz := zy.symm
    have m := two F ev a
    have n := two F ev a.symm
    have k := two F ev b.symm
    constructor
    · have bound := enough F {x,y,z} (by
        intro v hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl|rfl <;> assumption)
      simpa [xy,xz,yz] using bound
    · intro tri
      obtain ⟨w,c,wx⟩ := second F ev a.symm
      have zw : z ≠ w := by
        intro e
        subst w
        exact tri x y z a c b.symm
      have yw := c.ne
      have xw := wx.symm
      have t := two F ev c.symm
      have bound := enough F {x,y,z,w} (by
        intro v hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl|rfl|rfl <;> assumption)
      simpa [xy,xz,yz,xw,yw,zw] using bound

/-- F records host edges used once, s the number of their heavy connectors,
and p the number of edges used twice. Each light connector costs L-2. -/
theorem single_strip (ev : ∀ v, Even (F.degree v)) (L s p : ℕ) (large : 4 ≤ L)
    (tri : L = 4 → ∀ x y z, F.Adj x y → F.Adj y z → ¬ F.Adj z x)
    (heavy : s+p ≤ 1) (light : (F.edgeFinset.card-s+p)*(L-2) ≤ L)
    (cross : 0 < F.edgeFinset.card+p) :
    F.edgeFinset = ∅ ∧ p = 1 ∧ s = 0 := by
  by_cases u : F.edgeFinset.Nonempty
  · obtain ⟨h,k⟩ := projected F ev u
    by_cases e : L = 4
    · have := k (tri e)
      subst L
      omega
    · have l := Nat.mul_le_mul_right (L-2) (show 2 ≤ F.edgeFinset.card-s+p by omega)
      omega
  · have z := not_nonempty_iff_eq_empty.mp u
    rw [z,card_empty] at cross
    exact ⟨z,by omega,by omega⟩

lemma ports (L a b : ℕ) (h : 4 ≤ L) (x : 1 ≤ a) (y : 1 ≤ b) (l : L-2+a+b ≤ L) :
    a = 1 ∧ b = 1 := by omega

end Gilbert.ConnectorCount
#print axioms Gilbert.ConnectorCount.single_strip
