import Mathlib
open Finset BigOperators

namespace Gilbert.Fat
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Colour counting.** Edges of a bipartite graph on `V × V`, coloured so that at most `τ` colours
meet at each vertex and each class has at most `M` edges: then there are at most `√M · |V| · τ` edges. -/
theorem color_count (E : Finset (V × V)) (col : V × V → V) (τ M : ℝ)
    (h1 : ∀ x, (((E.filter fun e => e.1 = x).image col).card : ℝ) ≤ τ)
    (h2 : ∀ y, (((E.filter fun e => e.2 = y).image col).card : ℝ) ≤ τ)
    (hM : ∀ c, ((E.filter fun e => col e = c).card : ℝ) ≤ M) :
    (E.card : ℝ) ≤ √M * (Fintype.card V * τ) := by
  let U : V → Finset V := fun c => (E.filter fun e => col e = c).image Prod.fst
  let W : V → Finset V := fun c => (E.filter fun e => col e = c).image Prod.snd
  have swap : ∀ (π : V × V → V), ∑ c, (((E.filter fun e => col e = c).image π).card : ℝ)
      = ∑ x, (((E.filter fun e => π e = x).image col).card : ℝ) := by
    intro π
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
      (t := (univ : Finset V)) (fun c x => ∃ e ∈ E, col e = c ∧ π e = x)
    simp only [bipartiteAbove, bipartiteBelow] at this
    have e1 : ∀ c, (E.filter fun e => col e = c).image π
        = univ.filter fun x => ∃ e ∈ E, col e = c ∧ π e = x := by
      intro c; ext x; simp [and_assoc]
    have e2 : ∀ x, (E.filter fun e => π e = x).image col
        = univ.filter fun c => ∃ e ∈ E, col e = c ∧ π e = x := by
      intro x; ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨e, ⟨a, b⟩, c⟩ => ⟨e, a, c, b⟩, fun ⟨e, a, c, b⟩ => ⟨e, ⟨a, b⟩, c⟩⟩
    simp only [e1, e2]; exact_mod_cast this
  have hclass : ∀ c, ((E.filter fun e => col e = c).card : ℝ)
      ≤ √M * (((U c).card + (W c).card) / 2) := by
    intro c
    have hprod : ((E.filter fun e => col e = c).card : ℝ) ≤ (U c).card * (W c).card := by
      have : (E.filter fun e => col e = c) ⊆ U c ×ˢ W c := fun e he =>
        mem_product.mpr ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩
      have := card_le_card this
      rw [card_product] at this
      exact_mod_cast this
    set m : ℝ := ((E.filter fun e => col e = c).card : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hs : √m ≤ ((U c).card + (W c).card) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (((U c).card : ℝ) - (W c).card)]
    calc m = √m * √m := (Real.mul_self_sqrt hm).symm
      _ ≤ √M * (((U c).card + (W c).card) / 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (hM c)) hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have htot : (E.card : ℝ) = ∑ c, ((E.filter fun e => col e = c).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)
  have hU : ∑ c, ((U c).card : ℝ) ≤ Fintype.card V * τ := by
    rw [swap Prod.fst]
    exact (sum_le_card_nsmul _ _ _ fun x _ => h1 x).trans (by simp)
  have hW : ∑ c, ((W c).card : ℝ) ≤ Fintype.card V * τ := by
    rw [swap Prod.snd]
    exact (sum_le_card_nsmul _ _ _ fun x _ => h2 x).trans (by simp)
  rw [htot]
  refine (sum_le_sum fun c _ => hclass c).trans ?_
  rw [← mul_sum, ← sum_div, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  linarith

set_option linter.unusedSectionVars false

variable (G : SimpleGraph V)

/-- A choice of one geodesic for every ordered pair, parametrized by arc length. -/
structure PathSystem where
  P : V → V → ℕ → V
  start : ∀ x y, P x y 0 = x
  stop : ∀ x y, P x y (G.dist x y) = y
  geod : ∀ x y i j, i ≤ j → j ≤ G.dist x y → G.dist (P x y i) (P x y j) = j - i

variable {G} (Q : PathSystem G)

/-- Vertex set of the chosen geodesic from `x` to `y`. -/
noncomputable def PathSystem.side (x y : V) : Finset V := (range (G.dist x y + 1)).image (Q.P x y)

lemma side_split {x y c : V} (h : c ∈ Q.side x y) : G.dist x c + G.dist c y = G.dist x y := by
  simp only [PathSystem.side, mem_image, mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  have h1 := Q.geod x y 0 i (Nat.zero_le _) (by omega)
  have h2 := Q.geod x y i (G.dist x y) (by omega) le_rfl
  rw [Q.start] at h1; rw [Q.stop] at h2; omega

/-- `Δ(x,y,z)` has minsize at most `δ`: one point on each side, pairwise within `δ`. -/
def MinsizeLE (δ : ℕ) (x y z : V) : Prop :=
  ∃ a ∈ Q.side y z, ∃ b ∈ Q.side z x, ∃ c ∈ Q.side x y,
    G.dist a b ≤ δ ∧ G.dist b c ≤ δ ∧ G.dist c a ≤ δ

/-- `Δ(x,y,z)` is `δ`-slim: each side lies in the `δ`-neighbourhood of the other two. -/
def SlimLE (δ : ℕ) (x y z : V) : Prop :=
  (∀ c ∈ Q.side x y, ∃ a ∈ Q.side y z ∪ Q.side z x, G.dist c a ≤ δ) ∧
  (∀ c ∈ Q.side y z, ∃ a ∈ Q.side z x ∪ Q.side x y, G.dist c a ≤ δ) ∧
  (∀ c ∈ Q.side z x, ∃ a ∈ Q.side x y ∪ Q.side y z, G.dist c a ≤ δ)

/-- Some point of `[x,y]` is within `m` of both other sides. -/
def Near (m : ℕ) (x y z : V) : Prop :=
  ∃ c ∈ Q.side x y, (∃ a ∈ Q.side y z, G.dist c a ≤ m) ∧ (∃ b ∈ Q.side z x, G.dist c b ≤ m)

lemma MinsizeLE.near {δ : ℕ} {x y z : V} (h : MinsizeLE Q δ x y z) : Near Q δ x y z := by
  obtain ⟨a, ha, b, hb, c, hc, -, h2, h3⟩ := h
  exact ⟨c, hc, ⟨a, ha, h3⟩, ⟨b, hb, by rwa [SimpleGraph.dist_comm]⟩⟩

lemma SlimLE.near (hG : G.Connected) {δ : ℕ} {x y z : V} (h : SlimLE Q δ x y z) :
    Near Q (δ + 1) x y z := by
  classical
  have h := h.1
  -- the last point of `[x,y]` that is `δ`-close to `[z,x]`
  let A : ℕ → Prop := fun i => ∃ b ∈ Q.side z x, G.dist (Q.P x y i) b ≤ δ
  have hx : x ∈ Q.side z x := mem_image.mpr ⟨G.dist z x, by simp, Q.stop z x⟩
  have hy : y ∈ Q.side y z := mem_image.mpr ⟨0, by simp, Q.start y z⟩
  have hA0 : A 0 := ⟨x, hx, by rw [Q.start, SimpleGraph.dist_self]; exact Nat.zero_le _⟩
  set L := G.dist x y
  let i := Nat.findGreatest A L
  have hiL : i ≤ L := Nat.findGreatest_le _
  have hAi : A i := Nat.findGreatest_spec (P := A) (Nat.zero_le L) hA0
  have hmem : ∀ j ≤ L, Q.P x y j ∈ Q.side x y := fun j hj =>
    mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩
  obtain ⟨b, hb, hbd⟩ := hAi
  refine ⟨Q.P x y i, hmem i hiL, ?_, ⟨b, hb, by omega⟩⟩
  rcases Nat.eq_or_lt_of_le hiL with he | hlt
  · refine ⟨y, hy, ?_⟩
    rw [he, Q.stop, SimpleGraph.dist_self]; exact Nat.zero_le _
  · have hn : ¬ A (i + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hlt
    obtain ⟨a, ha, had⟩ := h _ (hmem (i + 1) hlt)
    rcases mem_union.mp ha with ha | ha
    · refine ⟨a, ha, ?_⟩
      have h1 := Q.geod x y i (i + 1) (Nat.le_succ i) hlt
      have h2 := hG.dist_triangle (u := Q.P x y i) (v := Q.P x y (i + 1)) (w := a)
      omega
    · exact absurd ⟨a, ha, had⟩ hn

/-- Neighbourhood bound summed up to radius `m`. -/
def nb (g : ℕ → ℝ) (m : ℕ) : ℝ := ∑ r ∈ range (m + 1), g r

/-- `T_D = Σ_{k+l ≤ D} g k · g l`. -/
def T (g : ℕ → ℝ) (D : ℕ) : ℝ := ∑ k ∈ range (D + 1), ∑ l ∈ range (D + 1 - k), g k * g l

variable {g : ℕ → ℝ}

lemma ball_le (hg : ∀ w r, ((univ.filter fun v => G.dist w v = r).card : ℝ) ≤ g r) (w : V) (m : ℕ) :
    ((univ.filter fun v => G.dist w v ≤ m).card : ℝ) ≤ nb g m := by
  have : (univ.filter fun v => G.dist w v ≤ m)
      = (range (m + 1)).biUnion fun r => univ.filter fun v => G.dist w v = r := by
    ext v; simp [Nat.lt_succ_iff]
  rw [this]
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  push_cast
  exact sum_le_sum fun r _ => hg w r

lemma nbhd_le (hg : ∀ w r, ((univ.filter fun v => G.dist w v = r).card : ℝ) ≤ g r)
    (hg0 : ∀ r, 0 ≤ g r) (x y : V) (m D : ℕ) (hD : G.dist x y ≤ D) (A : Finset V)
    (hA : ∀ c ∈ A, ∃ b ∈ Q.side x y, G.dist c b ≤ m) : (A.card : ℝ) ≤ (D + 1) * nb g m := by
  have h1 : A ⊆ (Q.side x y).biUnion fun b => univ.filter fun v => G.dist b v ≤ m := by
    intro c hc
    obtain ⟨b, hb, h⟩ := hA c hc
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨b, hb, by rwa [SimpleGraph.dist_comm]⟩
  have h2 : ((Q.side x y).card : ℝ) ≤ D + 1 := by
    have : (Q.side x y).card ≤ G.dist x y + 1 := card_image_le.trans (by simp)
    exact_mod_cast this.trans (by omega)
  have h3 : 0 ≤ nb g m := sum_nonneg fun r _ => hg0 r
  calc (A.card : ℝ) ≤ ∑ b ∈ Q.side x y, ((univ.filter fun v => G.dist b v ≤ m).card : ℝ) := by
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
    _ ≤ (Q.side x y).card * nb g m := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun b _ => ball_le hg b m
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3

lemma class_le (hg : ∀ w r, ((univ.filter fun v => G.dist w v = r).card : ℝ) ≤ g r)
    (hg0 : ∀ r, 0 ≤ g r) (c : V) (D : ℕ) (A : Finset (V × V))
    (hA : ∀ e ∈ A, G.dist c e.1 + G.dist c e.2 ≤ D) : (A.card : ℝ) ≤ T g D := by
  have h1 : A ⊆ (range (D + 1)).biUnion fun k => (range (D + 1 - k)).biUnion fun l =>
      (univ.filter fun v => G.dist c v = k) ×ˢ (univ.filter fun v => G.dist c v = l) := by
    intro e he
    have := hA e he
    simp only [mem_biUnion, mem_range, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨_, by omega, _, by omega, rfl, rfl⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card h1).trans card_biUnion_le)) ?_
  push_cast
  refine sum_le_sum fun k _ => ?_
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  push_cast
  refine sum_le_sum fun l _ => ?_
  rw [card_product]; push_cast
  exact mul_le_mul (hg c k) (hg c l) (Nat.cast_nonneg _) (hg0 k)

/-- **Theorem 1 (Q6), counting form.** `g r` bounds all spheres of radius `r`. The number of ordered
triples whose triangle has a point of `[x,y]` within `m` of both other sides is at most
`√(T_D)·(D+1)·nb(m)·N²` plus three times the number of triples whose first pair is at distance `> D`. -/
theorem near_count (hg : ∀ w r, ((univ.filter fun v => G.dist w v = r).card : ℝ) ≤ g r)
    (hg0 : ∀ r, 0 ≤ g r) (m D : ℕ) [∀ x y z, Decidable (Near Q m x y z)] :
    ((univ.filter fun p : V × V × V => Near Q m p.1 p.2.1 p.2.2).card : ℝ) ≤
      √(T g D) * ((D + 1) * nb g m) * (Fintype.card V : ℝ) ^ 2
        + 3 * (Fintype.card V * ((univ.filter fun e : V × V => D < G.dist e.1 e.2).card : ℝ)) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ)
  let E : V → Finset (V × V) := fun z => univ.filter fun e =>
    Near Q m e.1 e.2 z ∧ G.dist e.1 e.2 ≤ D ∧ G.dist e.2 z ≤ D ∧ G.dist z e.1 ≤ D
  have hE : ∀ z, ((E z).card : ℝ) ≤ √(T g D) * (N * ((D + 1) * nb g m)) := by
    intro z
    have hτ : 0 ≤ ((D : ℝ) + 1) * nb g m :=
      mul_nonneg (by positivity) (sum_nonneg fun r _ => hg0 r)
    let col : V × V → V := fun e => if h : Near Q m e.1 e.2 z then h.choose else e.1
    have hcol : ∀ e ∈ E z, col e ∈ Q.side e.1 e.2 ∧ (∃ a ∈ Q.side e.2 z, G.dist (col e) a ≤ m) ∧
        (∃ b ∈ Q.side z e.1, G.dist (col e) b ≤ m) := by
      intro e he
      have hn : Near Q m e.1 e.2 z := (mem_filter.mp he).2.1
      simp only [col, dif_pos hn]; exact hn.choose_spec
    refine color_count (E z) col _ _ ?_ ?_ ?_
    · intro x
      by_cases hx : G.dist z x ≤ D
      · refine nbhd_le Q hg hg0 z x m D hx _ fun c hc => ?_
        simp only [mem_image, mem_filter] at hc
        obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hc
        exact (hcol e he).2.2
      · have : (E z).filter (fun e => e.1 = x) = ∅ := by
          rw [filter_eq_empty_iff]; rintro e he rfl; exact hx (mem_filter.mp he).2.2.2.2
        rw [this]; simpa using hτ
    · intro y
      by_cases hy : G.dist y z ≤ D
      · refine nbhd_le Q hg hg0 y z m D hy _ fun c hc => ?_
        simp only [mem_image, mem_filter] at hc
        obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hc
        exact (hcol e he).2.1
      · have : (E z).filter (fun e => e.2 = y) = ∅ := by
          rw [filter_eq_empty_iff]; rintro e he rfl; exact hy (mem_filter.mp he).2.2.2.1
        rw [this]; simpa using hτ
    · intro c
      refine class_le hg hg0 c D _ fun e he => ?_
      obtain ⟨he', hc⟩ := mem_filter.mp he
      clear he
      have he := he'
      subst hc
      have h1 := side_split Q (hcol e he).1
      have h2 := (mem_filter.mp he).2.2.1
      rw [SimpleGraph.dist_comm (v := e.1)]; omega
  set far : Finset (V × V) := univ.filter fun e : V × V => D < G.dist e.1 e.2
  let f1 : (V × V) × V → V × V × V := fun p => (p.1.1, p.1.2, p.2)
  let f2 : (V × V) × V → V × V × V := fun p => (p.2, p.1.1, p.1.2)
  let f3 : (V × V) × V → V × V × V := fun p => (p.1.2, p.2, p.1.1)
  let near : Finset (V × V × V) := univ.biUnion fun z => (E z).image fun e => (e.1, e.2, z)
  have hcover : (univ.filter fun p : V × V × V => Near Q m p.1 p.2.1 p.2.2) ⊆
      near ∪ ((far ×ˢ univ).image f1 ∪ ((far ×ˢ univ).image f2 ∪ (far ×ˢ univ).image f3)) := by
    rintro ⟨x, y, z⟩ hp
    have hp : Near Q m x y z := (mem_filter.mp hp).2
    by_cases h1 : G.dist x y ≤ D
    · by_cases h2 : G.dist y z ≤ D
      · by_cases h3 : G.dist z x ≤ D
        · refine mem_union_left _ (mem_biUnion.mpr ⟨z, mem_univ _, mem_image.mpr ⟨(x, y), ?_, rfl⟩⟩)
          exact mem_filter.mpr ⟨mem_univ _, hp, h1, h2, h3⟩
        · refine mem_union_right _ (mem_union_right _ (mem_union_right _
            (mem_image.mpr ⟨((z, x), y), ?_, rfl⟩)))
          simp [far]; omega
      · refine mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_image.mpr ⟨((y, z), x), ?_, rfl⟩)))
        simp [far]; omega
    · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨((x, y), z), ?_, rfl⟩))
      simp [far]; omega
  have hfar : ∀ f : (V × V) × V → V × V × V,
      (((far ×ˢ (univ : Finset V)).image f).card : ℝ) ≤ N * far.card := by
    intro f
    have : ((far ×ˢ (univ : Finset V)).image f).card ≤ far.card * Fintype.card V :=
      card_image_le.trans (by simp)
    calc _ ≤ ((far.card * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  have hnear : (near.card : ℝ) ≤ √(T g D) * ((D + 1) * nb g m) * N ^ 2 := by
    calc (near.card : ℝ) ≤ ∑ z : V, ((E z).card : ℝ) := by
          exact_mod_cast card_biUnion_le.trans (sum_le_sum fun z _ => card_image_le)
      _ ≤ ∑ _z : V, √(T g D) * (N * ((D + 1) * nb g m)) := sum_le_sum fun z _ => hE z
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  have htot := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  have htot' : ((univ.filter fun p : V × V × V => Near Q m p.1 p.2.1 p.2.2).card : ℝ) ≤
      near.card + (((far ×ˢ univ).image f1).card + (((far ×ˢ univ).image f2).card
        + ((far ×ˢ univ).image f3).card)) := by exact_mod_cast htot
  linarith [hfar f1, hfar f2, hfar f3]

/-- **Theorem 1 (Q6), probability form**, for minsize and for slimness. `ρ` is the fraction of ordered
pairs at distance `> D`. -/
theorem thin_fraction [Nonempty V] (hG : G.Connected)
    (hg : ∀ w r, ((univ.filter fun v => G.dist w v = r).card : ℝ) ≤ g r) (hg0 : ∀ r, 0 ≤ g r)
    (δ D : ℕ) [∀ x y z, Decidable (MinsizeLE Q δ x y z)] [∀ x y z, Decidable (SlimLE Q δ x y z)]
    (ρ : ℝ) (hρ : ((univ.filter fun e : V × V => D < G.dist e.1 e.2).card : ℝ) = ρ * (Fintype.card V : ℝ) ^ 2) :
    ((univ.filter fun p : V × V × V => MinsizeLE Q δ p.1 p.2.1 p.2.2).card : ℝ) / (Fintype.card V : ℝ) ^ 3
      ≤ 3 * ρ + (D + 1) * nb g δ * √(T g D) / Fintype.card V ∧
    ((univ.filter fun p : V × V × V => SlimLE Q δ p.1 p.2.1 p.2.2).card : ℝ) / (Fintype.card V : ℝ) ^ 3
      ≤ 3 * ρ + (D + 1) * nb g (δ + 1) * √(T g D) / Fintype.card V := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have fin : ∀ (m : ℕ) (A : Finset (V × V × V)), (∀ p ∈ A, Near Q m p.1 p.2.1 p.2.2) →
      (A.card : ℝ) / (Fintype.card V : ℝ) ^ 3
        ≤ 3 * ρ + (D + 1) * nb g m * √(T g D) / Fintype.card V := by
    intro m A hA
    have h1 : (A.card : ℝ) ≤ ((univ.filter fun p : V × V × V => Near Q m p.1 p.2.1 p.2.2).card : ℝ) := by
      exact_mod_cast card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _, hA p hp⟩
    have h2 := h1.trans (near_count Q hg hg0 m D)
    rw [hρ] at h2
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring
  exact ⟨fin δ _ fun p hp => (mem_filter.mp hp).2.near Q,
    fin (δ + 1) _ fun p hp => (mem_filter.mp hp).2.near Q hG⟩

end Gilbert.Fat

#print axioms Gilbert.Fat.thin_fraction
