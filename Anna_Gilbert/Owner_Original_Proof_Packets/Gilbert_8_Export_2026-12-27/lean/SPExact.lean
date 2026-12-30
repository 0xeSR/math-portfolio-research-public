import Mathlib
import Glue
open Finset Gilbert.Glue

/-! Exactness of the treewidth-two recurrences (interval_repair.md §1), at budget level.
`Feas S E u v t c io`: some pseudometric on the vertex set `S` has terminal distance `t` and changes
at most `c` of the edges `E`, where edge lengths are read off the metric; with `io` it must also be
increase-only. Parallel: feasible iff both children are, at the same `t`, with budgets summing to at
most `c`. Series: feasible iff the children are, at some `x`, `y` with |x − y| ≤ t ≤ x + y. -/
namespace Gilbert.SPExact
variable {V : Type*} [DecidableEq V]

structure Edge (V : Type*) where
  a : V
  b : V
  w : ℝ

open Classical in
noncomputable def cost (d : V → V → ℝ) (E : List (Edge V)) : ℕ :=
  (E.filter (fun e => decide (d e.a e.b ≠ e.w))).length

def Feas (S : Finset V) (E : List (Edge V)) (u v : V) (t : ℝ) (c : ℕ) (io : Bool) : Prop :=
  ∃ d : V → V → ℝ, PM S d ∧ d u v = t ∧ cost d E ≤ c ∧ (io = true → ∀ e ∈ E, e.w ≤ d e.a e.b)

lemma cost_append (d : V → V → ℝ) (E F : List (Edge V)) :
    cost d (E ++ F) = cost d E + cost d F := by
  simp [cost, List.filter_append]

lemma cost_congr {d d' : V → V → ℝ} {E : List (Edge V)} (h : ∀ e ∈ E, d e.a e.b = d' e.a e.b) :
    cost d E = cost d' E := by
  unfold cost; congr 1; apply List.filter_congr; intro e he; simp [h e he]

lemma pm_mono {S T : Finset V} {d : V → V → ℝ} (h : PM T d) (hs : S ⊆ T) : PM S d :=
  ⟨fun x hx => h.zero x (hs hx), fun x hx y hy => h.symm x (hs hx) y (hs hy),
    fun x hx y hy z hz => h.tri x (hs hx) y (hs hy) z (hs hz)⟩

lemma pm_nonneg {S : Finset V} {d : V → V → ℝ} (h : PM S d) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ d x y := by
  have := h.tri x hx y hy x hx; rw [h.zero x hx, h.symm y hy x hx] at this; linarith

/-- **Parallel rule.** -/
theorem par_iff (S1 S2 : Finset V) (E1 E2 : List (Edge V)) (u v : V)
    (hu : u ∈ S1 ∩ S2) (hv : v ∈ S1 ∩ S2) (hint : S1 ∩ S2 ⊆ {u, v})
    (hE1 : ∀ e ∈ E1, e.a ∈ S1 ∧ e.b ∈ S1) (hE2 : ∀ e ∈ E2, e.a ∈ S2 ∧ e.b ∈ S2)
    (t : ℝ) (c : ℕ) (io : Bool) :
    Feas (S1 ∪ S2) (E1 ++ E2) u v t c io ↔
      ∃ c1 c2, c1 + c2 ≤ c ∧ Feas S1 E1 u v t c1 io ∧ Feas S2 E2 u v t c2 io := by
  have hu1 := (mem_inter.1 hu).1; have hu2 := (mem_inter.1 hu).2
  have hv1 := (mem_inter.1 hv).1; have hv2 := (mem_inter.1 hv).2
  constructor
  · rintro ⟨d, hd, hdt, hc, hio⟩
    refine ⟨cost d E1, cost d E2, by rw [← cost_append]; exact hc, ⟨d, pm_mono hd subset_union_left, hdt,
      le_rfl, fun h e he => hio h e (List.mem_append_left _ he)⟩, ⟨d, pm_mono hd subset_union_right, hdt,
      le_rfl, fun h e he => hio h e (List.mem_append_right _ he)⟩⟩
  · rintro ⟨c1, c2, hc, ⟨d1, h1, t1, k1, i1⟩, ⟨d2, h2, t2, k2, i2⟩⟩
    have hK : (S1 ∩ S2).Nonempty := ⟨u, hu⟩
    have hag : ∀ x ∈ S1 ∩ S2, ∀ y ∈ S1 ∩ S2, d1 x y = d2 x y := by
      intro x hx y hy
      have hx' := hint hx; have hy' := hint hy
      simp only [mem_insert, mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · rw [h1.zero _ hu1, h2.zero _ hu2]
      · rw [t1, t2]
      · rw [h1.symm _ hv1 _ hu1, h2.symm _ hv2 _ hu2, t1, t2]
      · rw [h1.zero _ hv1, h2.zero _ hv2]
    obtain ⟨hPM, hA, hB⟩ := glue_PM h1 h2 hag hK
    refine ⟨glue S1 S2 d1 d2 hK, hPM, by rw [hA u hu1 v hv1, t1], ?_, ?_⟩
    · rw [cost_append, cost_congr (d' := d1) (fun e he => hA _ (hE1 e he).1 _ (hE1 e he).2),
        cost_congr (d' := d2) (fun e he => hB _ (hE2 e he).1 _ (hE2 e he).2)]
      omega
    · intro h e he
      rcases List.mem_append.1 he with he | he
      · rw [hA _ (hE1 e he).1 _ (hE1 e he).2]; exact i1 h e he
      · rw [hB _ (hE2 e he).1 _ (hE2 e he).2]; exact i2 h e he

/-- The pseudometric on three distinct points with prescribed sides. -/
noncomputable def tri3 (u m v : V) (x y t : ℝ) (p q : V) : ℝ :=
  if p = q then 0
  else if (p = u ∧ q = m) ∨ (p = m ∧ q = u) then x
  else if (p = m ∧ q = v) ∨ (p = v ∧ q = m) then y
  else t

lemma tri3_PM {u m v : V} (hum : u ≠ m) (hmv : m ≠ v) (huv : u ≠ v) {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ y + t) (h2 : y ≤ x + t) (h3 : t ≤ x + y) :
    PM {u, m, v} (tri3 u m v x y t) := by
  have ht : 0 ≤ t := by linarith
  refine ⟨fun p _ => by simp [tri3], ?_, ?_⟩
  · intro p hp q hq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp [tri3, hum, hmv, huv, hum.symm, hmv.symm, huv.symm]
  · intro p hp q hq r hr
    simp only [mem_insert, mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;>
      simp [tri3, hum, hmv, huv, hum.symm, hmv.symm, huv.symm] <;> linarith

/-- **Series rule.** -/
theorem ser_iff (S1 S2 : Finset V) (E1 E2 : List (Edge V)) (u m v : V)
    (hu : u ∈ S1) (hm1 : m ∈ S1) (hm2 : m ∈ S2) (hv : v ∈ S2) (hint : S1 ∩ S2 ⊆ {m})
    (hum : u ≠ m) (hmv : m ≠ v) (huv : u ≠ v)
    (hE1 : ∀ e ∈ E1, e.a ∈ S1 ∧ e.b ∈ S1) (hE2 : ∀ e ∈ E2, e.a ∈ S2 ∧ e.b ∈ S2)
    (t : ℝ) (c : ℕ) (io : Bool) :
    Feas (S1 ∪ S2) (E1 ++ E2) u v t c io ↔
      ∃ x y c1 c2, c1 + c2 ≤ c ∧ 0 ≤ x ∧ 0 ≤ y ∧ x ≤ y + t ∧ y ≤ x + t ∧ t ≤ x + y ∧
        Feas S1 E1 u m x c1 io ∧ Feas S2 E2 m v y c2 io := by
  have hvS1 : v ∉ S1 := fun h => hmv (by
    have := hint (mem_inter.2 ⟨h, hv⟩); rw [mem_singleton] at this; exact this.symm)
  have huS2 : u ∉ S2 := fun h => hum (by
    have := hint (mem_inter.2 ⟨hu, h⟩); rw [mem_singleton] at this; exact this)
  constructor
  · rintro ⟨d, hd, hdt, hc, hio⟩
    have mu : u ∈ S1 ∪ S2 := mem_union_left _ hu
    have mm : m ∈ S1 ∪ S2 := mem_union_left _ hm1
    have mv : v ∈ S1 ∪ S2 := mem_union_right _ hv
    refine ⟨d u m, d m v, cost d E1, cost d E2, by rw [← cost_append]; exact hc,
      pm_nonneg hd mu mm, pm_nonneg hd mm mv, ?_, ?_, ?_, ⟨d, pm_mono hd subset_union_left, rfl, le_rfl,
      fun h e he => hio h e (List.mem_append_left _ he)⟩, ⟨d, pm_mono hd subset_union_right, rfl, le_rfl,
      fun h e he => hio h e (List.mem_append_right _ he)⟩⟩
    · have := hd.tri u mu v mv m mm; rw [hdt, hd.symm v mv m mm] at this; linarith
    · have := hd.tri m mm u mu v mv; rw [hdt, hd.symm m mm u mu] at this; linarith
    · have := hd.tri u mu m mm v mv; rw [hdt] at this; linarith
  · rintro ⟨x, y, c1, c2, hc, hx, hy, h1, h2, h3, ⟨d1, p1, t1, k1, i1⟩, ⟨d2, p2, t2, k2, i2⟩⟩
    -- glue d1 with the terminal triangle along {u, m}
    have hT := tri3_PM hum hmv huv hx hy h1 h2 h3
    set T := tri3 u m v x y t
    have T_um : T u m = x := by simp [T, tri3, hum]
    have T_mv : T m v = y := by simp [T, tri3, hmv, hum.symm, huv.symm]
    have T_uv : T u v = t := by simp [T, tri3, huv, hum, hum.symm, hmv, hmv.symm]
    have K1 : (S1 ∩ {u, m, v}).Nonempty := ⟨u, by simp [hu]⟩
    have ag1 : ∀ p ∈ S1 ∩ {u, m, v}, ∀ q ∈ S1 ∩ {u, m, v}, d1 p q = T p q := by
      intro p hp q hq
      have hp' := mem_inter.1 hp; have hq' := mem_inter.1 hq
      simp only [mem_insert, mem_singleton] at hp' hq'
      rcases hp' with ⟨hp1, rfl | rfl | rfl⟩ <;> rcases hq' with ⟨hq1, rfl | rfl | rfl⟩ <;>
        first | exact absurd hp1 hvS1 | exact absurd hq1 hvS1 | skip
      · rw [p1.zero _ hu, hT.zero _ (by simp)]
      · rw [t1, T_um]
      · rw [p1.symm _ hm1 _ hu, t1, hT.symm _ (by simp) _ (by simp), T_um]
      · rw [p1.zero _ hm1, hT.zero _ (by simp)]
    obtain ⟨P1, A1, B1⟩ := glue_PM p1 hT ag1 K1
    set d' := glue S1 {u, m, v} d1 T K1
    -- glue the result with d2 along {m, v}
    have K2 : ((S1 ∪ {u, m, v}) ∩ S2).Nonempty := ⟨m, by simp [hm1, hm2]⟩
    have ag2 : ∀ p ∈ (S1 ∪ {u, m, v}) ∩ S2, ∀ q ∈ (S1 ∪ {u, m, v}) ∩ S2, d' p q = d2 p q := by
      have sub : ∀ p ∈ (S1 ∪ {u, m, v}) ∩ S2, p = m ∨ p = v := by
        intro p hp
        rcases mem_union.1 (mem_inter.1 hp).1 with h | h
        · left; simpa using hint (mem_inter.2 ⟨h, (mem_inter.1 hp).2⟩)
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact absurd (mem_inter.1 hp).2 huS2
          · left; rfl
          · right; rfl
      intro p hp q hq
      rcases sub p hp with rfl | rfl <;> rcases sub q hq with rfl | rfl
      · rw [P1.zero _ (by simp [hm1]), p2.zero _ hm2]
      · rw [B1 _ (by simp) _ (by simp), T_mv, t2]
      · rw [B1 _ (by simp) _ (by simp), hT.symm _ (by simp) _ (by simp), T_mv, p2.symm _ hv _ hm2, t2]
      · rw [P1.zero _ (by simp), p2.zero _ hv]
    obtain ⟨P2, A2, B2⟩ := glue_PM P1 p2 ag2 K2
    have hset : (S1 ∪ {u, m, v}) ∪ S2 = S1 ∪ S2 := by
      ext p; simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ((h | rfl | rfl | rfl) | h)
        · exact Or.inl h
        · exact Or.inl hu
        · exact Or.inl hm1
        · exact Or.inr hv
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    refine ⟨glue (S1 ∪ {u, m, v}) S2 d' d2 K2, hset ▸ P2, ?_, ?_, ?_⟩
    · rw [A2 _ (by simp) _ (by simp), B1 _ (by simp) _ (by simp), T_uv]
    · have e1 : ∀ e ∈ E1, glue (S1 ∪ {u, m, v}) S2 d' d2 K2 e.a e.b = d1 e.a e.b := fun e he => by
        rw [A2 _ (mem_union_left _ (hE1 e he).1) _ (mem_union_left _ (hE1 e he).2),
          A1 _ (hE1 e he).1 _ (hE1 e he).2]
      rw [cost_append, cost_congr e1, cost_congr (d' := d2) (fun e he => B2 _ (hE2 e he).1 _ (hE2 e he).2)]
      omega
    · intro h e he
      rcases List.mem_append.1 he with he | he
      · rw [A2 _ (mem_union_left _ (hE1 e he).1) _ (mem_union_left _ (hE1 e he).2),
          A1 _ (hE1 e he).1 _ (hE1 e he).2]; exact i1 h e he
      · rw [B2 _ (hE2 e he).1 _ (hE2 e he).2]; exact i2 h e he


/-- **Leaf rule.** A single edge of length `w`: feasible at terminal distance `t` and budget `c` iff
`t ≥ 0` and either `t = w` (kept), or one change is allowed (and, increase-only, `t ≥ w`). -/
theorem leaf_iff (u v : V) (huv : u ≠ v) (w t : ℝ) (c : ℕ) (io : Bool) :
    Feas {u, v} [⟨u, v, w⟩] u v t c io ↔ 0 ≤ t ∧ (t = w ∨ (1 ≤ c ∧ (io = true → w ≤ t))) := by
  constructor
  · rintro ⟨d, hd, hdt, hc, hio⟩
    have h0 : 0 ≤ d u v := pm_nonneg hd (by simp) (by simp)
    rw [hdt] at h0
    refine ⟨h0, ?_⟩
    by_cases h : t = w
    · exact Or.inl h
    · right
      refine ⟨?_, fun hi => by have := hio hi ⟨u, v, w⟩ (by simp); simpa [hdt] using this⟩
      have : cost d [⟨u, v, w⟩] = 1 := by simp [cost, hdt, h]
      omega
  · rintro ⟨ht, h⟩
    refine ⟨fun p q => if p = q then 0 else t, ⟨fun p _ => by simp, ?_, ?_⟩, by simp [huv], ?_, ?_⟩
    · intro p hp q hq; by_cases e : p = q <;> simp [e, eq_comm]
    · intro p _ q _ r _
      by_cases e1 : p = r
      · rw [if_pos e1]; split_ifs <;> linarith
      · rw [if_neg e1]
        by_cases e2 : p = q
        · rw [if_pos e2, if_neg (fun h => e1 (e2.trans h))]; linarith
        · rw [if_neg e2]; split_ifs <;> linarith
    · rcases h with h | ⟨h1, _⟩
      · simp [cost, huv, h]
      · by_cases e : t = w
        · simp [cost, huv, e]
        · have : cost (fun p q => if p = q then (0:ℝ) else t) [⟨u, v, w⟩] = 1 := by simp [cost, huv, e]
          omega
    · intro hi e he
      simp only [List.mem_singleton] at he; subst he
      simp only [huv, if_false]
      rcases h with h | ⟨_, h2⟩
      · exact h.ge
      · exact h2 hi

end Gilbert.SPExact

#print axioms Gilbert.SPExact.par_iff
#print axioms Gilbert.SPExact.ser_iff
#print axioms Gilbert.SPExact.leaf_iff
