import Mathlib
open Finset

/-! Metric repair equals the nearest pseudometric (interval_repair.md §1). On a connected finite graph with
edge weights ≥ 1: some consistent positive edge-length assignment changes at most `c` edges iff some
pseudometric on the vertices disagrees with the weight on at most `c` edges. With `io`, both sides must
also be increase-only. Lengths → metric: shortest-walk distance. Metric → lengths: max with the discrete
metric (the "floor at one"). -/
namespace Gilbert.MRPseudo
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def wt (ℓ : Sym2 V → ℝ) {x y : V} (p : G.Walk x y) : ℝ := (p.edges.map ℓ).sum

/-- Consistency: no edge is longer than a walk joining its ends. -/
def Consistent (ℓ : Sym2 V → ℝ) : Prop := ∀ x y, G.Adj x y → ∀ p : G.Walk x y, ℓ s(x, y) ≤ wt G ℓ p

def IsPM (d : V → V → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

noncomputable def spd (ℓ : Sym2 V → ℝ) (x y : V) : ℝ := sInf (Set.range (fun p : G.Walk x y => wt G ℓ p))

variable {G}

lemma wt_nonneg {ℓ : Sym2 V → ℝ} (hℓ : ∀ e ∈ G.edgeSet, 0 ≤ ℓ e) {x y : V} (p : G.Walk x y) :
    0 ≤ wt G ℓ p :=
  List.sum_nonneg (fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact hℓ e (p.edges_subset_edgeSet he))

lemma bdd {ℓ : Sym2 V → ℝ} (hℓ : ∀ e ∈ G.edgeSet, 0 ≤ ℓ e) (x y : V) :
    BddBelow (Set.range (fun p : G.Walk x y => wt G ℓ p)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact wt_nonneg hℓ p⟩

lemma spd_le {ℓ : Sym2 V → ℝ} (hℓ : ∀ e ∈ G.edgeSet, 0 ≤ ℓ e) {x y : V} (p : G.Walk x y) :
    spd G ℓ x y ≤ wt G ℓ p := csInf_le (bdd hℓ x y) ⟨p, rfl⟩

lemma le_spd {ℓ : Sym2 V → ℝ} (hc : G.Connected) {x y : V} {a : ℝ}
    (h : ∀ p : G.Walk x y, a ≤ wt G ℓ p) : a ≤ spd G ℓ x y := by
  haveI : Nonempty (G.Walk x y) := hc.preconnected x y
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact h p)

lemma wt_append (ℓ : Sym2 V → ℝ) {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    wt G ℓ (p.append q) = wt G ℓ p + wt G ℓ q := by
  simp [wt, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

lemma wt_reverse (ℓ : Sym2 V → ℝ) {x y : V} (p : G.Walk x y) : wt G ℓ p.reverse = wt G ℓ p := by
  simp [wt, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

theorem spd_PM {ℓ : Sym2 V → ℝ} (hc : G.Connected) (hℓ : ∀ e ∈ G.edgeSet, 0 ≤ ℓ e) :
    IsPM (spd G ℓ) := by
  refine ⟨fun x => le_antisymm ?_ (le_spd hc (fun p => wt_nonneg hℓ p)), fun x y => ?_, fun x y z => ?_⟩
  · have := spd_le hℓ (SimpleGraph.Walk.nil : G.Walk x x); simpa [wt] using this
  · apply le_antisymm
    · exact le_spd hc (fun p => by rw [← wt_reverse]; exact spd_le hℓ p.reverse)
    · exact le_spd hc (fun p => by rw [← wt_reverse]; exact spd_le hℓ p.reverse)
  · have key : ∀ (p : G.Walk x y) (q : G.Walk y z), spd G ℓ x z ≤ wt G ℓ p + wt G ℓ q :=
      fun p q => (spd_le hℓ (p.append q)).trans_eq (wt_append ℓ p q)
    have h1 : ∀ q : G.Walk y z, spd G ℓ x z - wt G ℓ q ≤ spd G ℓ x y :=
      fun q => le_spd hc (fun p => by linarith [key p q])
    have h2 : spd G ℓ x z - spd G ℓ x y ≤ spd G ℓ y z := le_spd hc (fun q => by linarith [h1 q])
    linarith

/-- On an edge, the shortest-walk distance of a consistent assignment is the edge's own length. -/
lemma spd_edge {ℓ : Sym2 V → ℝ} (hc : G.Connected) (hℓ : ∀ e ∈ G.edgeSet, 0 ≤ ℓ e)
    (hcons : Consistent G ℓ) {x y : V} (h : G.Adj x y) : spd G ℓ x y = ℓ s(x, y) := by
  apply le_antisymm
  · have := spd_le hℓ (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil); simpa [wt] using this
  · exact le_spd hc (hcons x y h)

/-- The floored metric: maximum with the discrete metric. -/
def fl (d : V → V → ℝ) (x y : V) : ℝ := if x = y then 0 else max (d x y) 1

lemma fl_PM {d : V → V → ℝ} (hd : IsPM d) : IsPM (fl d) := by
  refine ⟨fun x => by simp [fl], fun x y => ?_, fun x y z => ?_⟩
  · by_cases e : x = y
    · subst e; rfl
    · simp [fl, e, Ne.symm e, hd.2.1 x y]
  · unfold fl
    by_cases exz : x = z
    · simp only [exz, if_true]; split_ifs <;> first | linarith | (apply add_nonneg <;> positivity) |
        (have := le_max_right (d z y) 1; have := le_max_right (d y z) 1; linarith)
    · rw [if_neg exz]
      by_cases exy : x = y
      · subst exy; simp [exz]
      · by_cases eyz : y = z
        · subst eyz; simp [exy]
        · rw [if_neg exy, if_neg eyz]
          have t := hd.2.2 x y z
          apply max_le
          · linarith [le_max_left (d x y) 1, le_max_left (d y z) 1]
          · linarith [le_max_right (d x y) 1, le_max_right (d y z) 1]

lemma fl_symm {d : V → V → ℝ} (hd : IsPM d) : ∀ a b : V, fl d a b = fl d b a := (fl_PM hd).2.1

/-- Walks are at least as long as the floored distance between their ends. -/
lemma fl_le_wt {d : V → V → ℝ} (hd : IsPM d) :
    ∀ {x y : V} (p : G.Walk x y), fl d x y ≤ wt G (Sym2.lift ⟨fl d, fl_symm hd⟩) p
  | _, _, .nil => by simp [fl, wt]
  | x, y, .cons (v := z) h p => by
    have ih := fl_le_wt hd p
    have t := (fl_PM hd).2.2 x z y
    have : wt G (Sym2.lift ⟨fl d, fl_symm hd⟩) (SimpleGraph.Walk.cons h p) =
        fl d x z + wt G (Sym2.lift ⟨fl d, fl_symm hd⟩) p := by
      simp [wt, SimpleGraph.Walk.edges_cons]
    rw [this]; linarith

/-- **Metric repair = nearest pseudometric.** -/
theorem mr_iff_pm (hc : G.Connected) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (c : ℕ)
    (io : Bool) :
    (∃ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) ∧ Consistent G ℓ ∧
        (io = true → ∀ e ∈ G.edgeSet, w e ≤ ℓ e) ∧ (G.edgeFinset.filter (fun e => ℓ e ≠ w e)).card ≤ c) ↔
    (∃ d : V → V → ℝ, IsPM d ∧ ∃ ℓ : Sym2 V → ℝ, (∀ x y, G.Adj x y → ℓ s(x, y) = d x y) ∧
        (io = true → ∀ e ∈ G.edgeSet, w e ≤ ℓ e) ∧ (G.edgeFinset.filter (fun e => ℓ e ≠ w e)).card ≤ c) := by
  constructor
  · rintro ⟨ℓ, hpos, hcons, hio, hcard⟩
    have hℓ : ∀ e ∈ G.edgeSet, 0 ≤ ℓ e := fun e he => (hpos e he).le
    exact ⟨spd G ℓ, spd_PM hc hℓ, ℓ, fun x y h => (spd_edge hc hℓ hcons h).symm, hio, hcard⟩
  · rintro ⟨d, hd, ℓ, hread, hio, hcard⟩
    set ℓ' : Sym2 V → ℝ := Sym2.lift ⟨fl d, fl_symm hd⟩
    have read' : ∀ x y, ℓ' s(x, y) = fl d x y := fun x y => rfl
    have edge_val : ∀ x y, G.Adj x y → ℓ' s(x, y) = max (d x y) 1 := fun x y h => by
      rw [read']; simp [fl, G.ne_of_adj h]
    refine ⟨ℓ', ?_, ?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ x y => rw [edge_val x y he]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
    · intro x y h p; rw [read']; exact fl_le_wt hd p
    · intro hi e he
      induction e using Sym2.ind with
      | _ x y => rw [edge_val x y he]; exact (hio hi s(x, y) he).trans ((hread x y he).symm ▸ le_max_left _ _)
    · refine le_trans (card_le_card ?_) hcard
      intro e he
      simp only [mem_filter] at he ⊢
      refine ⟨he.1, fun hl => he.2 ?_⟩
      have hes := (SimpleGraph.mem_edgeFinset).1 he.1
      induction e using Sym2.ind with
      | _ x y =>
        rw [edge_val x y hes, ← hread x y hes, hl]
        exact max_eq_left (hw _ hes)

end Gilbert.MRPseudo

#print axioms Gilbert.MRPseudo.mr_iff_pm
