import Mathlib
open Finset

namespace Gilbert.Cut

/-- Total weight of a walk. -/
def walkWeight {W : Type*} {G : SimpleGraph W} (w : Sym2 W → ℝ) {x y : W} (p : G.Walk x y) : ℝ :=
  (p.edges.map w).sum

/-- `w` is consistent: no edge is heavier than a walk joining its ends. -/
def Consistent {W : Type*} (G : SimpleGraph W) (w : Sym2 W → ℝ) : Prop :=
  ∀ x y, G.Adj x y → ∀ p : G.Walk x y, w s(x, y) ≤ walkWeight w p

/-- `S` supports a metric repair of `(G, w)`. -/
def MRFeasible {W : Type*} (G : SimpleGraph W) (w : Sym2 W → ℝ) (S : Finset (Sym2 W)) : Prop :=
  ↑S ⊆ G.edgeSet ∧ ∃ w' : Sym2 W → ℝ, (∀ e, 0 ≤ w' e) ∧ (∀ e ∈ G.edgeSet, e ∉ S → w' e = w e) ∧
    Consistent G w'

/-- `S` supports an increase-only metric repair of `(G, w)`. -/
def IOMRFeasible {W : Type*} (G : SimpleGraph W) (w : Sym2 W → ℝ) (S : Finset (Sym2 W)) : Prop :=
  ↑S ⊆ G.edgeSet ∧ ∃ w' : Sym2 W → ℝ, (∀ e, 0 ≤ w' e) ∧ (∀ e ∈ G.edgeSet, w e ≤ w' e) ∧
    (∀ e ∈ G.edgeSet, e ∉ S → w' e = w e) ∧ Consistent G w'

lemma IOMRFeasible.mr {W : Type*} {G : SimpleGraph W} {w : Sym2 W → ℝ} {S : Finset (Sym2 W)}
    (h : IOMRFeasible G w S) : MRFeasible G w S :=
  let ⟨a, w', b, _, c, d⟩ := h; ⟨a, w', b, c, d⟩

variable {V : Type*} [DecidableEq V]

/-- `F` is an `ℓ`-bounded `s`–`t` cut: no `s`–`t` walk with at most `ℓ` edges survives. -/
def BoundedCut (G : SimpleGraph V) (s t : V) (ℓ : ℕ) (F : Finset (Sym2 V)) : Prop :=
  ↑F ⊆ G.edgeSet ∧ ∀ p : (G.deleteEdges ↑F).Walk s t, ℓ < p.length

/-- New vertices: `(j, false)` is `s_j`, `(j, true)` is `t_j`. -/
abbrev Vtx (V : Type*) (k : ℕ) := V ⊕ (Fin (k + 1) × Bool)

/-- Adjacency: `G`, the pendant edges `s s_j`, `t t_j`, and the heavy edges `s_j t_j`. -/
def adj (G : SimpleGraph V) (s t : V) (k : ℕ) : Vtx V k → Vtx V k → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr (_, b) => u = if b then t else s
  | .inr (_, b), .inl u => u = if b then t else s
  | .inr (i, b), .inr (j, c) => i = j ∧ b ≠ c

def G' (G : SimpleGraph V) (s t : V) (k : ℕ) : SimpleGraph (Vtx V k) where
  Adj := adj G s t k
  symm := by
    rintro (u | ⟨i, b⟩) (v | ⟨j, c⟩) h
    · exact G.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    rintro (u | ⟨i, b⟩) h
    · exact G.loopless u h
    · exact h.2 rfl

/-- Weight `2ℓ + 5` on the heavy edges (both ends new), `2` on all others. -/
noncomputable def wt (V : Type*) (k ℓ : ℕ) : Sym2 (Vtx V k) → ℝ :=
  Sym2.lift ⟨fun x y => if x.isRight ∧ y.isRight then 2 * ℓ + 5 else 2, by
    intro x y; simp only [and_comm]⟩

/-- Base vertex in `V`. -/
def base (s t : V) {k : ℕ} : Vtx V k → V
  | .inl u => u
  | .inr (_, b) => if b then t else s

/-- Length of the pendant edge. -/
def pend {k : ℕ} : Vtx V k → ℕ∞
  | .inl _ => 0
  | .inr _ => 1

/-- Truncated (halved) distance after the cut. -/
noncomputable def rho (H : SimpleGraph V) (s t : V) {k : ℕ} (x y : Vtx V k) : ℕ∞ :=
  if x = y then 0 else H.edist (base s t x) (base s t y) + pend x + pend y

lemma rho_symm (H : SimpleGraph V) (s t : V) {k : ℕ} (x y : Vtx V k) :
    rho H s t x y = rho H s t y x := by
  unfold rho; simp only [eq_comm (a := x), SimpleGraph.edist_comm (u := base s t x)]
  split_ifs <;> [rfl; ring]

lemma rho_triangle (H : SimpleGraph V) (s t : V) {k : ℕ} (x y z : Vtx V k) :
    rho H s t x z ≤ rho H s t x y + rho H s t y z := by
  unfold rho
  by_cases h1 : x = z
  · simp [h1]
  by_cases h2 : x = y
  · subst h2; simp [h1]
  by_cases h3 : y = z
  · subst h3; simp [h1]
  simp only [h1, h2, h3, if_false]
  have := SimpleGraph.edist_triangle (G := H) (u := base s t x) (v := base s t y) (w := base s t z)
  calc _ ≤ (H.edist (base s t x) (base s t y) + H.edist (base s t y) (base s t z)) + pend x + pend z := by
        gcongr
    _ ≤ (H.edist (base s t x) (base s t y) + H.edist (base s t y) (base s t z)) + pend x + pend z
          + (pend y + pend y) := le_self_add
    _ = _ := by ring

/-- Truncated weight `min (2ℓ+5) (2a)`, a natural number. -/
noncomputable def R (ℓ : ℕ) (a : ℕ∞) : ℕ := (min a (ℓ + 3 : ℕ)).toNat * 2 ⊓ (2 * ℓ + 5)

lemma R_coe (ℓ a : ℕ) : R ℓ (a : ℕ∞) = min (min a (ℓ + 3) * 2) (2 * ℓ + 5) := by
  have h : min (a : ℕ∞) ((ℓ + 3 : ℕ) : ℕ∞) = ((min a (ℓ + 3) : ℕ) : ℕ∞) := by
    rcases le_total a (ℓ + 3) with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]
  unfold R; rw [h, ENat.toNat_coe]

lemma R_top (ℓ : ℕ) : R ℓ ⊤ = 2 * ℓ + 5 := by
  unfold R; rw [min_eq_right le_top, ENat.toNat_coe]; omega

lemma R_mono (ℓ : ℕ) {a b : ℕ∞} (h : a ≤ b) : R ℓ a ≤ R ℓ b := by
  induction b using ENat.recTopCoe with
  | top =>
    rw [R_top]; exact min_le_right _ _
  | coe b =>
    induction a using ENat.recTopCoe with
    | top => simp at h
    | coe a =>
      have : a ≤ b := by exact_mod_cast h
      rw [R_coe, R_coe]; omega

lemma R_add (ℓ : ℕ) (a b : ℕ∞) : R ℓ (a + b) ≤ R ℓ a + R ℓ b := by
  induction a using ENat.recTopCoe with
  | top => rw [top_add, R_top]; omega
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => rw [add_top, R_top]; omega
    | coe b => rw [← Nat.cast_add, R_coe, R_coe, R_coe]; omega

/-- The repaired weight function. -/
noncomputable def newWt (H : SimpleGraph V) (s t : V) (k ℓ : ℕ) : Sym2 (Vtx V k) → ℝ :=
  Sym2.lift ⟨fun x y => (R ℓ (rho H s t x y) : ℝ), fun x y => by simp only [rho_symm H s t x y]⟩

/-- Walk weights dominate the truncated distance, so the new weights are consistent. -/
lemma newWt_walk (H : SimpleGraph V) (s t : V) (k ℓ : ℕ) {K : SimpleGraph (Vtx V k)}
    {x y : Vtx V k} (p : K.Walk x y) :
    (R ℓ (rho H s t x y) : ℝ) ≤ walkWeight (newWt H s t k ℓ) p := by
  induction p with
  | nil => simp [walkWeight, rho, R]
  | @cons u v z h p ih =>
    have h1 : (R ℓ (rho H s t u z) : ℝ) ≤ R ℓ (rho H s t u v) + R ℓ (rho H s t v z) := by
      exact_mod_cast (R_mono ℓ (rho_triangle H s t u v z)).trans (R_add ℓ _ _)
    have h2 : walkWeight (newWt H s t k ℓ) (SimpleGraph.Walk.cons h p)
        = R ℓ (rho H s t u v) + walkWeight (newWt H s t k ℓ) p := by
      simp [walkWeight, newWt]
    rw [h2]; linarith

/-- Embedding of old edges. -/
def oldEdge (k : ℕ) : Sym2 V ↪ Sym2 (Vtx V k) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

omit [DecidableEq V] in
lemma edist_eq_one {H : SimpleGraph V} {u v : V} (h : H.Adj u v) : H.edist u v = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.mpr h

/-- (⇐) A bounded cut gives an increase-only repair supported on the same edges. -/
theorem iomr_of_cut (G : SimpleGraph V) (s t : V) (k ℓ : ℕ) (F : Finset (Sym2 V))
    (hF : BoundedCut G s t ℓ F) :
    IOMRFeasible (G' G s t k) (wt V k ℓ) (F.map (oldEdge k)) := by
  obtain ⟨hFG, hcut⟩ := hF
  set H := G.deleteEdges (↑F : Set (Sym2 V)) with hH
  have hst : ((ℓ + 1 : ℕ) : ℕ∞) ≤ H.edist s t := by
    refine le_iInf fun p => ?_
    exact_mod_cast hcut p
  have R1 : R ℓ 1 = 2 := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, R_coe]; omega
  have heavy : ∀ a : ℕ∞, ((ℓ + 1 : ℕ) : ℕ∞) ≤ a → R ℓ (a + 1 + 1) = 2 * ℓ + 5 := by
    intro a ha
    refine le_antisymm (min_le_right _ _) ?_
    have h1 : ((ℓ + 1 : ℕ) : ℕ∞) + 1 + 1 ≤ a + 1 + 1 := by gcongr
    refine le_trans ?_ (R_mono ℓ h1)
    rw [show ((ℓ + 1 : ℕ) : ℕ∞) + 1 + 1 = ((ℓ + 1 + 1 + 1 : ℕ) : ℕ∞) by push_cast; rfl, R_coe]; omega
  -- values of the new weights
  have key : ∀ x y, adj G s t k x y →
      ((R ℓ (rho H s t x y) : ℝ) = wt V k ℓ s(x, y)) ∨
      (∃ u v, x = .inl u ∧ y = .inl v ∧ s(u, v) ∈ F ∧ wt V k ℓ s(x, y) ≤ R ℓ (rho H s t x y)) := by
    rintro (u | ⟨i, b⟩) (v | ⟨j, c⟩) h
    · have huv : G.Adj u v := h
      by_cases hm : s(u, v) ∈ F
      · right
        refine ⟨u, v, rfl, rfl, hm, ?_⟩
        have hne : (Sum.inl u : Vtx V k) ≠ .inl v := fun e => huv.ne (Sum.inl_injective e)
        have h1 : (1 : ℕ∞) ≤ rho H s t (.inl u : Vtx V k) (.inl v) := by
          simp only [rho, hne, if_false, base, pend, add_zero]
          exact ENat.one_le_iff_ne_zero.mpr (by simpa using huv.ne)
        have h2 := R_mono ℓ h1
        rw [R1] at h2
        simp only [wt, Sym2.lift_mk, Sum.isRight_inl]
        simpa using (by exact_mod_cast h2 : (2 : ℝ) ≤ R ℓ (rho H s t (.inl u : Vtx V k) (.inl v)))
      · left
        have hne : (Sum.inl u : Vtx V k) ≠ .inl v := fun e => huv.ne (Sum.inl_injective e)
        have hadj : H.Adj u v := by
          rw [hH, SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simpa using hm⟩
        simp [rho, hne, base, pend, edist_eq_one hadj, R1, wt]
    · left
      have hu : u = if c then t else s := h
      simp [rho, base, pend, hu, R1, wt]
    · left
      have hu : v = if b then t else s := h
      simp [rho, base, pend, hu, R1, wt]
    · left
      obtain ⟨rfl, hbc⟩ := h
      have hne : (Sum.inr (i, b) : Vtx V k) ≠ .inr (i, c) := by simpa using hbc
      have hd : ((ℓ + 1 : ℕ) : ℕ∞) ≤ H.edist (base s t (.inr (i, b) : Vtx V k)) (base s t (.inr (i, c) : Vtx V k)) := by
        cases b <;> cases c <;> simp_all [base]
        rw [SimpleGraph.edist_comm]; exact hst
      simp only [rho, hne, if_false, pend, heavy _ hd, wt, Sym2.lift_mk]
      simp
  refine ⟨?_, newWt H s t k ℓ, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [coe_map, Set.mem_image, mem_coe] at he
    obtain ⟨e, he, rfl⟩ := he
    have := hFG (mem_coe.mpr he)
    induction e with | _ u v => exact this
  · intro e; induction e with | _ x y => simp [newWt]
  · intro e he
    induction e with | _ x y =>
    rcases key x y he with h | ⟨u, v, -, -, -, h⟩
    · exact h.symm.le
    · exact h
  · intro e he hS
    induction e with | _ x y =>
    rcases key x y he with h | ⟨u, v, rfl, rfl, hm, -⟩
    · exact h
    · exact absurd (mem_map_of_mem (oldEdge k) hm) hS
  · intro x y _ p
    exact newWt_walk H s t k ℓ p

/-- (⇒) A repair of size at most `k` contains a bounded cut of size at most `k`. -/
theorem cut_of_mr (G : SimpleGraph V) (s t : V) (k ℓ : ℕ) (S : Finset (Sym2 (Vtx V k)))
    (hS : MRFeasible (G' G s t k) (wt V k ℓ) S) (hk : S.card ≤ k) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ BoundedCut G s t ℓ F := by
  classical
  obtain ⟨hSG, w', -, hw', hcons⟩ := hS
  -- the three edges of copy `j`
  let E : Fin (k + 1) → Finset (Sym2 (Vtx V k)) := fun j =>
    {s(.inl s, .inr (j, false)), s(.inr (j, false), .inr (j, true)), s(.inr (j, true), .inl t)}
  have hj : ∃ j, Disjoint (E j) S := by
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ j, ∃ e, e ∈ E j ∧ e ∈ S := fun j => by
      have := hcon j; rw [not_disjoint_iff] at this; exact this
    choose e he1 he2 using h1
    have hinj : Function.Injective e := by
      intro i j hij
      have hi := he1 i; have hj := he1 j; rw [hij] at hi
      simp only [E, mem_insert, mem_singleton] at hi hj
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
        rw [hi] at hj <;> simp at hj <;> tauto
    have := card_le_card_of_injOn (s := (univ : Finset (Fin (k + 1)))) (t := S) e
      (fun j _ => he2 j) hinj.injOn
    simp at this; omega
  obtain ⟨j, hj⟩ := hj
  have hun : ∀ e ∈ E j, e ∈ (G' G s t k).edgeSet → w' e = wt V k ℓ e := fun e he h =>
    hw' e h (disjoint_left.mp hj he)
  have a1 : (G' G s t k).Adj (.inr (j, false)) (.inl s) := by
    show s = if false then t else s; simp
  have a2 : (G' G s t k).Adj (.inr (j, false)) (.inr (j, true)) := ⟨rfl, by simp⟩
  have a3 : (G' G s t k).Adj (.inl t) (.inr (j, true)) := by
    show t = if true then t else s; simp
  refine ⟨S.preimage (oldEdge k) (oldEdge k).injective.injOn, ?_, ?_, ?_⟩
  · refine le_trans ?_ hk
    rw [← card_map (oldEdge k)]
    refine card_le_card fun e he => ?_
    simp only [mem_map, mem_preimage] at he
    obtain ⟨a, ha, rfl⟩ := he; exact ha
  · intro e he
    simp only [coe_preimage, Set.mem_preimage, mem_coe] at he
    have := hSG (mem_coe.mpr he)
    induction e with | _ u v => exact this
  · intro p
    -- lift the surviving walk and close it with copy `j`
    have lift : ∀ {u v : V} (p : (G.deleteEdges (↑(S.preimage (oldEdge k)
        (oldEdge k).injective.injOn) : Set (Sym2 V))).Walk u v),
        ∃ q : (G' G s t k).Walk (.inl u) (.inl v), walkWeight w' q = 2 * p.length := by
      intro u v p
      induction p with
      | nil => exact ⟨.nil, by simp [walkWeight]⟩
      | @cons u v z h p ih =>
        obtain ⟨q, hq⟩ := ih
        rw [SimpleGraph.deleteEdges_adj] at h
        have ha : (G' G s t k).Adj (.inl u) (.inl v) := h.1
        refine ⟨.cons ha q, ?_⟩
        have hnot : s((.inl u : Vtx V k), .inl v) ∉ S := by
          intro hm; exact h.2 (by simpa [oldEdge] using hm)
        have h2 : w' s(.inl u, .inl v) = 2 := by
          rw [hw' _ ha hnot]; simp [wt]
        simp only [walkWeight, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
          SimpleGraph.Walk.length_cons] at *
        rw [hq, h2]; push_cast; ring
    obtain ⟨q, hq⟩ := lift p
    have h1 := hcons _ _ a2 (.cons a1 (q.append (.cons a3 .nil)))
    simp only [walkWeight, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_nil, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_nil, List.sum_nil] at h1 hq
    rw [hq, hun _ (by simp [E]) a2, hun s(.inr (j, false), .inl s) (by simp [E, Sym2.eq_swap]) a1,
      hun s(.inl t, .inr (j, true)) (by simp [E, Sym2.eq_swap]) a3] at h1
    simp only [wt, Sym2.lift_mk, Sum.isRight_inl, Sum.isRight_inr] at h1
    norm_num at h1
    have : (ℓ : ℝ) < p.length := by linarith
    exact_mod_cast this

/-- **Theorem C (Q4), reduction.** For every graph `G`, terminals `s, t` and numbers `k, ℓ`, the weighted
graph `(G' , wt)` has a (increase-only) metric repair of size `≤ k` iff `G` has an `ℓ`-bounded `s`–`t`
edge cut of size `≤ k`. The parameter `k` is unchanged and only the weights `2` and `2ℓ+5` occur. -/
theorem reduction (G : SimpleGraph V) (s t : V) (k ℓ : ℕ) :
    ((∃ S : Finset (Sym2 (Vtx V k)), S.card ≤ k ∧ MRFeasible (G' G s t k) (wt V k ℓ) S) ↔
      ∃ F : Finset (Sym2 V), F.card ≤ k ∧ BoundedCut G s t ℓ F) ∧
    ((∃ S : Finset (Sym2 (Vtx V k)), S.card ≤ k ∧ IOMRFeasible (G' G s t k) (wt V k ℓ) S) ↔
      ∃ F : Finset (Sym2 V), F.card ≤ k ∧ BoundedCut G s t ℓ F) := by
  refine ⟨⟨fun ⟨S, h, hS⟩ => cut_of_mr G s t k ℓ S hS h, fun ⟨F, h, hF⟩ =>
    ⟨_, by rwa [card_map], (iomr_of_cut G s t k ℓ F hF).mr⟩⟩,
    ⟨fun ⟨S, h, hS⟩ => cut_of_mr G s t k ℓ S hS.mr h, fun ⟨F, h, hF⟩ =>
    ⟨_, by rwa [card_map], iomr_of_cut G s t k ℓ F hF⟩⟩⟩

end Gilbert.Cut

#print axioms Gilbert.Cut.reduction
