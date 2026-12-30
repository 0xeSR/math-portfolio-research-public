import Bivalued
/-! Q1, L=2. Three broken triangles. Slots 0 and 1 are shared
light edges and slots 2, 3 and 4 are the three private heavy edges.
The two other boundary edges are the ports already paid for. -/
namespace Gilbert.StripAssembly
open Gilbert.Bivalued SimpleGraph Finset

abbrev Choice := Finset (Fin 5)
def Covers (x y : Prop) (P : Choice) :=
  (x ∨ 0 ∈ P ∨ 2 ∈ P) ∧ (0 ∈ P ∨ 1 ∈ P ∨ 3 ∈ P) ∧ (y ∨ 1 ∈ P ∨ 4 ∈ P)

open scoped Classical
noncomputable def fee (x y : Prop) : ℕ := 1 + if x ∨ y then 0 else 1

lemma lower (x y : Prop) (P : Choice) (ok : Covers x y P) : fee x y ≤ P.card := by
  obtain ⟨l,m,r⟩ := ok
  unfold fee
  split
  · have h : P.Nonempty := by
      rcases m with a|a|a <;> exact ⟨_,a⟩
    exact card_pos.mpr h
  · rename_i h
    push_neg at h
    have pair (i j : Fin 5) (ne : i ≠ j) (a : i ∈ P) (b : j ∈ P) : 2 ≤ P.card := by
      have t := card_le_card (show ({i,j} : Choice) ⊆ P from insert_subset a (singleton_subset_iff.mpr b))
      simpa [ne] using t
    rcases l.resolve_left h.1 with a|a <;> rcases r.resolve_left h.2 with b|b <;>
      exact pair _ _ (by decide) a b

lemma attain (x y : Prop) : ∃ P : Choice, Covers x y P ∧ P.card = fee x y := by
  by_cases h : x
  · exact ⟨{1},by simp [Covers,h],by simp [fee,h]⟩
  by_cases k : y
  · exact ⟨{0},by simp [Covers,k],by simp [fee,k]⟩
  exact ⟨{0,1},by simp [Covers],by simp [fee,h,k]⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

lemma sum_fee (P : Ports H) (x y : Sym2 V → Prop)
    (ports : ∀ e ∈ H.edgeFinset, (x e ∨ y e) ↔ e ∉ bare H P) :
    ∑ e ∈ H.edgeFinset, fee (x e) (y e) = H.edgeFinset.card + (bare H P).card := by
  have eq : ∀ e ∈ H.edgeFinset, fee (x e) (y e) = 1 + if e ∈ bare H P then 1 else 0 := by
    intro e he
    unfold fee
    simp [ports e he,ite_not]
  rw [sum_congr rfl eq,sum_add_distrib,← sum_filter]
  have sub : bare H P ⊆ H.edgeFinset := filter_subset _ _
  have r : H.edgeFinset.filter (fun e => e ∈ bare H P) = bare H P := by
    ext e
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  simp [r]

/-- The residual local choices can be any sets of internal edges,
subject to the separate local minimum-cost condition. -/
theorem assembly {E : Type*} (c₀ : V → ℕ)
    (localOK : Ports H → V → Finset E → Prop) (left right : Ports H → Sym2 V → Prop)
    (port : ∀ P, ∀ e ∈ H.edgeFinset, (left P e ∨ right P e) ↔ e ∉ bare H P)
    (localCost : ∀ P u,
      let k := c₀ u + if u ∈ unpaid H P then 1 else 0
      (∃ X, localOK P u X ∧ X.card = k) ∧ ∀ X, localOK P u X → k ≤ X.card)
    (k : ℕ) :
    (∃ (P : Ports H) (X : V → Finset E) (Y : Sym2 V → Choice),
      (∀ u, localOK P u (X u)) ∧
      (∀ e ∈ H.edgeFinset, Covers (left P e) (right P e) (Y e)) ∧
      P.card + (∑ u, (X u).card) + (∑ e ∈ H.edgeFinset, (Y e).card) ≤
        ∑ u, c₀ u + 2 * H.edgeFinset.card + k) ↔ ∃ C, IsVC H C ∧ C.card ≤ k := by
  rw [← reduction_value_strip H c₀ k]
  have total (P : Ports H) : (∑ u, (c₀ u + if u ∈ unpaid H P then 1 else 0)) =
      (∑ u, c₀ u) + (unpaid H P).card := by
    rw [sum_add_distrib,← sum_filter]
    simp
  constructor
  · rintro ⟨P,X,Y,a,b,l⟩
    have x := sum_le_sum (s:=univ) (fun u _ => (localCost P u).2 (X u) (a u))
    have y := sum_le_sum (s:=H.edgeFinset) (fun e he => lower _ _ (Y e) (b e he))
    rw [total] at x
    rw [sum_fee H P (left P) (right P) (port P)] at y
    exact ⟨P,by unfold cost; omega⟩
  · rintro ⟨P,l⟩
    choose X a b using (fun u => (localCost P u).1)
    choose Y c d using (fun e => attain (left P e) (right P e))
    refine ⟨P,X,Y,a,fun e _ => c e,?_⟩
    rw [sum_congr rfl (fun u _ => b u),sum_congr rfl (fun e _ => d e),total,sum_fee H P (left P) (right P) (port P)]
    unfold cost at l
    omega

end Gilbert.StripAssembly
#print axioms Gilbert.StripAssembly.assembly
