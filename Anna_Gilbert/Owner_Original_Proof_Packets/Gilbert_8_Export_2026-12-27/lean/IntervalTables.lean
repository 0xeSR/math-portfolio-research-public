import Mathlib
open Finset

/-! Two further pieces of the treewidth-two interval algorithm (interval_repair.md).
1. The series rule: from terminal-distance intervals [a,b] and [u,v] of the two children, the outer
   terminal distance t is achievable (some x ∈ [a,b], y ∈ [u,v] form a triangle with t) iff
   a − v ≤ t, u − b ≤ t and t ≤ b + v.
2. The parallel counting bound. On a sequence of cells (points and open intervals, in order) a cost
   function takes values f 0, …, f k ≤ M. `runs f k c` counts the maximal runs of cells with f ≤ c, i.e.
   the components of the sublevel set; `B` sums this over the budgets c < M. For the capped sum
   h = min M (f + g): B h ≤ B f + B g. -/
namespace Gilbert.IntervalTables

theorem series_iff {a b u v t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) (huv : u ≤ v)
    (ht : 0 ≤ t) :
    (∃ x y, a ≤ x ∧ x ≤ b ∧ u ≤ y ∧ y ≤ v ∧ |x - y| ≤ t ∧ t ≤ x + y) ↔
      (a - v ≤ t ∧ u - b ≤ t ∧ t ≤ b + v) := by
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    have k := abs_le.mp h5
    exact ⟨by linarith [k.1, k.2], by linarith [k.1, k.2], by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    set x := max a (max (t - v) (u - t)) with hxdef
    have hx1 : a ≤ x := le_max_left _ _
    have hxa : t - v ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    have hxb : u - t ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
    have hx2 : x ≤ b := max_le hab (max_le (by linarith) (by linarith))
    have hxv : x ≤ t + v := max_le (by linarith) (max_le (by linarith) (by linarith))
    have hx0 : 0 ≤ x := le_trans ha hx1
    set y := max u |x - t| with hydef
    have hy1 : u ≤ y := le_max_left _ _
    have hy3 : |x - t| ≤ y := le_max_right _ _
    have hy2 : y ≤ v := max_le huv (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hyx : y ≤ x + t := max_le (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have e1 : x - t ≤ y := (le_abs_self _).trans hy3
    have e2 : t - x ≤ y := by
      have := neg_abs_le (x - t); linarith
    refine ⟨x, y, hx1, hx2, hy1, hy2, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- Number of maximal runs of cells `0..k` on which `f ≤ c`. -/
def runs (f : ℕ → ℕ) (k c : ℕ) : ℕ :=
  ((range (k + 1)).filter (fun i => f i ≤ c ∧ (i = 0 ∨ c < f (i - 1)))).card

/-- Total number of sublevel components over the budgets `c < M`. -/
def B (f : ℕ → ℕ) (k M : ℕ) : ℕ := ∑ c ∈ range M, runs f k c

lemma count_window (a b M : ℕ) :
    ((range M).filter (fun c => a ≤ c ∧ c < b)).card = min b M - min a M := by
  have : (range M).filter (fun c => a ≤ c ∧ c < b) = Ico a (min b M) := by
    ext c; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

/-- Jump-counting identity: runs either start at cell 0 or where the value drops past the budget. -/
theorem B_eq (f : ℕ → ℕ) (k M : ℕ) :
    B f k M = (M - min (f 0) M) + ∑ i ∈ range k, (min (f i) M - min (f (i + 1)) M) := by
  classical
  unfold B runs
  simp_rw [card_filter]
  rw [sum_comm, sum_range_succ']
  rw [add_comm]
  congr 1
  · rw [← card_filter]
    have e : (range M).filter (fun c => f 0 ≤ c ∧ (0 = 0 ∨ c < f (0 - 1))) = Ico (f 0) M := by
      ext c; simp only [mem_filter, mem_range, mem_Ico, true_or, and_true]; omega
    rw [e, Nat.card_Ico]; omega
  · apply sum_congr rfl; intro i _
    rw [← card_filter, ← count_window (f (i + 1)) (f i) M]
    congr 1; ext c; simp only [mem_filter, mem_range, Nat.add_sub_cancel]; omega

/-- **Parallel bound.** -/
theorem parallel_bound (f g : ℕ → ℕ) (k M : ℕ) (hf : ∀ i, f i ≤ M) (hg : ∀ i, g i ≤ M) :
    B (fun i => min M (f i + g i)) k M ≤ B f k M + B g k M := by
  rw [B_eq, B_eq, B_eq]
  have mf : ∀ i, min (f i) M = f i := fun i => min_eq_left (hf i)
  have mg : ∀ i, min (g i) M = g i := fun i => min_eq_left (hg i)
  have mh : ∀ i, min (min M (f i + g i)) M = min M (f i + g i) :=
    fun i => min_eq_left (min_le_left _ _)
  simp only [mf, mg, mh]
  have h0 : M - min M (f 0 + g 0) ≤ (M - f 0) + (M - g 0) := by omega
  have hs : ∑ i ∈ range k, (min M (f i + g i) - min M (f (i + 1) + g (i + 1))) ≤
      ∑ i ∈ range k, ((f i - f (i + 1)) + (g i - g (i + 1))) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib] at hs
  omega

end Gilbert.IntervalTables

#print axioms Gilbert.IntervalTables.series_iff
#print axioms Gilbert.IntervalTables.B_eq
#print axioms Gilbert.IntervalTables.parallel_bound
