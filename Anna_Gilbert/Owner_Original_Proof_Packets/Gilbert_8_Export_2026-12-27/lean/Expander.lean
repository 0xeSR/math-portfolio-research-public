import FourPoint
open Finset BigOperators

namespace Gilbert
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge expansion `α`: every `U` with at most half the vertices sends at least `α|U|` edges out. -/
def EdgeExpansion (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Prop :=
  ∀ U : Finset V, 2 * U.card ≤ Fintype.card V →
    α * U.card ≤ ∑ u ∈ U, ((G.neighborFinset u \ U).card : ℝ)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ball of radius `r` around `x`. -/
noncomputable def ball (x : V) (r : ℕ) : Finset V := univ.filter fun y => G.dist x y ≤ r

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma ball_mono (x : V) {r s : ℕ} (h : r ≤ s) : ball G x r ⊆ ball G x s := fun y hy => by
  simp only [ball, mem_filter, mem_univ, true_and] at *; omega

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma ball_step (hG : G.Connected) (x : V) (r : ℕ) {u v : V} (hu : u ∈ ball G x r)
    (h : G.Adj u v) : v ∈ ball G x (r + 1) := by
  simp only [ball, mem_filter, mem_univ, true_and] at *
  have h1 := hG.dist_triangle (u := x) (v := u) (w := v)
  have h2 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  omega

/-- The new sphere is large while the ball holds at most half the vertices. -/
lemma growth_small (hG : G.Connected) {d : ℕ} (hd : ∀ v, G.degree v ≤ d) {α : ℝ}
    (hα : EdgeExpansion G α) (x : V) (r : ℕ) (h : 2 * (ball G x r).card ≤ Fintype.card V) :
    α * (ball G x r).card ≤ d * (((ball G x (r + 1)).card : ℝ) - (ball G x r).card) := by
  set B := ball G x r
  set B' := ball G x (r + 1)
  have hsub : B ⊆ B' := ball_mono G x (Nat.le_succ r)
  have hdc : ∑ u ∈ B, (G.neighborFinset u \ B).card = ∑ v ∈ B' \ B, (B.filter fun u => G.Adj u v).card := by
    have h0 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := B' \ B)
      (fun u v => G.Adj u v)
    simp only [bipartiteAbove, bipartiteBelow] at h0
    rw [← h0]
    refine sum_congr rfl fun u hu => congrArg card ?_
    ext v
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_filter]
    exact ⟨fun ⟨a, b⟩ => ⟨⟨ball_step G hG x r hu a, b⟩, a⟩, fun ⟨⟨_, b⟩, a⟩ => ⟨a, b⟩⟩
  have hle : ∑ v ∈ B' \ B, (B.filter fun u => G.Adj u v).card ≤ (B' \ B).card * d := by
    refine sum_le_card_nsmul _ _ _ fun v _ => (card_le_card ?_).trans (hd v)
    intro u hu
    simp only [mem_filter] at hu
    simpa using hu.2.symm
  have h1 := hα B h
  have h2 : (∑ u ∈ B, ((G.neighborFinset u \ B).card : ℝ)) ≤ ((B' \ B).card : ℝ) * d := by
    exact_mod_cast hdc.le.trans hle
  have h3 : ((B' \ B).card : ℝ) = (B'.card : ℝ) - B.card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rw [h3] at h2; linarith

/-- The new sphere is a large part of the complement once the ball holds half the vertices. -/
lemma growth_large (hG : G.Connected) {d : ℕ} (hd : ∀ v, G.degree v ≤ d) {α : ℝ}
    (hα : EdgeExpansion G α) (x : V) (r : ℕ) (h : Fintype.card V ≤ 2 * (ball G x r).card) :
    α * ((Fintype.card V : ℝ) - (ball G x r).card)
      ≤ d * (((ball G x (r + 1)).card : ℝ) - (ball G x r).card) := by
  set B := ball G x r
  set B' := ball G x (r + 1)
  have hsub : B ⊆ B' := ball_mono G x (Nat.le_succ r)
  have hc : (Bᶜ).card = Fintype.card V - B.card := card_compl B
  have hBn : B.card ≤ Fintype.card V := card_le_univ B
  have h1 := hα Bᶜ (by omega)
  have hle : ∑ u ∈ Bᶜ, (G.neighborFinset u \ Bᶜ).card ≤ (B' \ B).card * d := by
    have : ∑ u ∈ B' \ B, (G.neighborFinset u \ Bᶜ).card
        = ∑ u ∈ Bᶜ, (G.neighborFinset u \ Bᶜ).card := by
      refine sum_subset (fun u hu => by simp only [mem_sdiff, mem_compl] at *; exact hu.2) ?_
      intro u hu hu'
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv
      simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_compl, not_not] at hv hu hu'
      exact hu' ⟨ball_step G hG x r hv.2 hv.1.symm, hu⟩
    rw [← this]
    refine sum_le_card_nsmul _ _ _ fun v _ => (card_le_card sdiff_subset).trans ?_
    simpa using hd v
  have h2 : (∑ u ∈ Bᶜ, ((G.neighborFinset u \ Bᶜ).card : ℝ)) ≤ ((B' \ B).card : ℝ) * d := by
    exact_mod_cast hle
  have h3 : ((B' \ B).card : ℝ) = (B'.card : ℝ) - B.card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rw [h3] at h2
  rw [hc, Nat.cast_sub hBn] at h1
  linarith

/-- `|a − f|` counted by thresholds. -/
lemma abs_sub_eq_count (a f R : ℕ) (ha : a ≤ R) (hf : f ≤ R) :
    |(a : ℝ) - f| = ∑ r ∈ range R, (if r < f then (if a ≤ r then (1 : ℝ) else 0)
      else (if a ≤ r then 0 else 1)) := by
  have e : ∀ r, (if r < f then (if a ≤ r then (1 : ℝ) else 0) else (if a ≤ r then 0 else 1))
      = if (a ≤ r ∧ r < f) ∨ (f ≤ r ∧ r < a) then 1 else 0 := by
    intro r; split_ifs <;> first | rfl | omega
  simp only [e]
  rw [sum_boole]
  rcases le_total a f with h | h
  · have : (range R).filter (fun r => (a ≤ r ∧ r < f) ∨ (f ≤ r ∧ r < a)) = Ico a f := by
      ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    have : (a : ℝ) ≤ f := by exact_mod_cast h
    linarith
  · have : (range R).filter (fun r => (a ≤ r ∧ r < f) ∨ (f ≤ r ∧ r < a)) = Ico f a := by
      ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico, Nat.cast_sub h, abs_of_nonneg]
    have : (f : ℝ) ≤ a := by exact_mod_cast h
    linarith

/-- For every `x` there is a radius `f` with `α · Σ_y |dist x y − f| ≤ d · n`. -/
theorem concentration (hG : G.Connected) {d : ℕ} (hd : ∀ v, G.degree v ≤ d) {α : ℝ}
    (hα : EdgeExpansion G α) (x : V) :
    ∃ f : ℕ, α * ∑ y, |(G.dist x y : ℝ) - f| ≤ d * Fintype.card V := by
  classical
  set n := Fintype.card V
  have hR : ∃ R, ∀ y, G.dist x y ≤ R :=
    ⟨univ.sup (G.dist x), fun y => le_sup (f := G.dist x) (mem_univ y)⟩
  obtain ⟨R, hR⟩ := hR
  have hfull : (ball G x R).card = n := by
    have : ball G x R = univ := by ext y; simp [ball, hR y]
    rw [this, card_univ]
  have hex : ∃ r, n ≤ 2 * (ball G x r).card := ⟨R, by omega⟩
  set f := Nat.find hex
  have hfR : f ≤ R := Nat.find_min' hex (by omega)
  refine ⟨f, ?_⟩
  have h1 : ∑ y, |(G.dist x y : ℝ) - f| = ∑ r ∈ range R,
      (if r < f then ((ball G x r).card : ℝ) else (n : ℝ) - (ball G x r).card) := by
    simp only [fun y => abs_sub_eq_count (G.dist x y) f R (hR y) hfR]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [sum_boole]; rfl
    · have : ∀ y, (if G.dist x y ≤ r then (0 : ℝ) else 1) = 1 - if G.dist x y ≤ r then 1 else 0 := by
        intro y; split_ifs <;> simp
      simp only [this, sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rfl
  rw [h1, mul_sum]
  have h2 : ∀ r ∈ range R, α * (if r < f then ((ball G x r).card : ℝ) else (n : ℝ) - (ball G x r).card)
      ≤ d * (((ball G x (r + 1)).card : ℝ) - (ball G x r).card) := by
    intro r _
    split_ifs with h
    · have := Nat.find_min hex h
      exact growth_small G hG hd hα x r (by omega)
    · have h3 := Nat.find_spec hex
      have h4 : (ball G x f).card ≤ (ball G x r).card :=
        card_le_card (ball_mono G x (not_lt.mp h))
      change n ≤ 2 * (ball G x f).card at h3
      exact growth_large G hG hd hα x r (by omega)
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, sum_range_sub (fun r => ((ball G x r).card : ℝ)), hfull]
  have : (0 : ℝ) ≤ (ball G x 0).card := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith

omit [Fintype V] [DecidableEq V] in
/-- The four-point defect is at most half the total deviation of the six distances from any `K`. -/
lemma fp_le_const (g : V → V → ℝ) (K : ℝ) (x y z w : V) :
    fp g x y z w ≤ six (fun u v => |g u v - K|) x y z w / 2 :=
  fp_le_six g (fun _ _ => K) x y z w (by simp [fp])

/-- **Theorem 3 (Q8).** A connected graph with maximum degree at most `d` and edge expansion `α > 0`
has average four-point hyperbolicity at most `9 d / α`, independently of the number of vertices. -/
theorem expander_avgFp_le [Nonempty V] (hG : G.Connected) {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα : EdgeExpansion G α) :
    avgFp (fun x y => (G.dist x y : ℝ)) ≤ 9 * d / α := by
  classical
  choose f hf using concentration G hG hd hα
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set c : ℝ := d * n / α
  have hf' : ∀ x, ∑ y, |(G.dist x y : ℝ) - f x| ≤ c := fun x => by
    rw [le_div_iff₀ hα0, mul_comm]; exact hf x
  -- f(x) and f(y) are close on average
  have hff : ∑ y, ∑ x, |(f x : ℝ) - f y| ≤ ∑ _y : V, 2 * c := by
    have h1 : ∑ y, ∑ x, |(f x : ℝ) - f y| ≤
        ∑ y, ∑ x, (|(G.dist x y : ℝ) - f x| + |(G.dist y x : ℝ) - f y|) := by
      refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
      rw [SimpleGraph.dist_comm (u := y) (v := x), abs_sub_comm (G.dist x y : ℝ) (f x)]
      exact abs_sub_le _ _ _
    refine h1.trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm]
    have h2 := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => hf' x
    have h3 : ∑ _y : V, 2 * c = ∑ _y : V, c + ∑ _y : V, c := by rw [← sum_add_distrib]; simp [two_mul]
    rw [h3]; exact add_le_add h2 h2
  obtain ⟨y0, -, hy0⟩ := exists_le_of_sum_le univ_nonempty hff
  set K : ℝ := (f y0 : ℝ)
  -- all distances concentrate around K
  have hK : ∑ x, ∑ y, |(G.dist x y : ℝ) - K| ≤ 3 * c * n := by
    have h1 : ∑ x, ∑ y, |(G.dist x y : ℝ) - K| ≤
        ∑ x, ∑ y, (|(G.dist x y : ℝ) - f x| + |(f x : ℝ) - K|) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => abs_sub_le _ _ _
    refine h1.trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    have h2 := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => hf' x
    simp only [sum_const, card_univ, nsmul_eq_mul] at h2
    have h3 : (Fintype.card V : ℝ) * ∑ x, |(f x : ℝ) - K| ≤ n * (2 * c) :=
      mul_le_mul_of_nonneg_left hy0 hn.le
    simp only [n] at *; nlinarith
  have h4 : ∑ x, ∑ y, ∑ z, ∑ w, fp (fun x y => (G.dist x y : ℝ)) x y z w ≤
      ∑ x, ∑ y, ∑ z, ∑ w, six (fun u v => |(G.dist u v : ℝ) - K|) x y z w / 2 :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ =>
      fp_le_const _ K x y z w
  simp only [← sum_div] at h4
  rw [sum_six] at h4
  unfold avgFp
  rw [div_le_iff₀ (by positivity)]
  refine h4.trans ?_
  have h5 : 6 * n ^ 2 * (∑ x, ∑ y, |(G.dist x y : ℝ) - K|) / 2 ≤ 6 * n ^ 2 * (3 * c * n) / 2 := by
    have : 0 ≤ 6 * n ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hK this
    linarith
  refine h5.trans (le_of_eq ?_)
  simp only [c]; field_simp; ring

end Gilbert

#print axioms Gilbert.expander_avgFp_le
