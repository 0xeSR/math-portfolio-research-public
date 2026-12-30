import Mathlib
open Finset BigOperators

namespace Gilbert
variable {V : Type*} [Fintype V]

/-- Four-point defect: (largest pair sum − second largest pair sum)/2. -/
noncomputable def fp (d : V → V → ℝ) (x y z w : V) : ℝ :=
  let a := d x y + d z w
  let b := d x z + d y w
  let c := d x w + d y z
  (max a (max b c) - max (min a b) (max (min a c) (min b c))) / 2

/-- Sum over the six pairs of a quadruple. -/
def six (g : V → V → ℝ) (x y z w : V) : ℝ :=
  g x y + g z w + (g x z + g y w) + (g x w + g y z)

omit [Fintype V] in
/-- If the largest pair sum is attained twice, every sum is below one of the other two. -/
lemma top_twice {a b c : ℝ}
    (h : max a (max b c) = max (min a b) (max (min a c) (min b c))) :
    (a ≤ b ∨ a ≤ c) ∧ (b ≤ a ∨ b ≤ c) ∧ (c ≤ a ∨ c ≤ b) := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> push_neg at hc <;> obtain ⟨h1, h2⟩ := hc
  · have : max a (max b c) = a := max_eq_left (max_le h1.le h2.le)
    rw [this] at h
    have : max (min a b) (max (min a c) (min b c)) < a :=
      max_lt ((min_le_right _ _).trans_lt h1)
        (max_lt ((min_le_right _ _).trans_lt h2) ((min_le_left _ _).trans_lt h1))
    linarith
  · have : max a (max b c) = b := le_antisymm (max_le h1.le (max_le le_rfl h2.le))
      ((le_max_left _ _).trans (le_max_right _ _))
    rw [this] at h
    have : max (min a b) (max (min a c) (min b c)) < b :=
      max_lt ((min_le_left _ _).trans_lt h1)
        (max_lt ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h2))
    linarith
  · have : max a (max b c) = c := le_antisymm (max_le h1.le (max_le h2.le le_rfl))
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [this] at h
    have : max (min a b) (max (min a c) (min b c)) < c :=
      max_lt ((min_le_left _ _).trans_lt h1)
        (max_lt ((min_le_left _ _).trans_lt h1) ((min_le_left _ _).trans_lt h2))
    linarith

omit [Fintype V] in
lemma defect_perturb (a b c a' b' c' : ℝ)
    (h0 : max a' (max b' c') = max (min a' b') (max (min a' c') (min b' c'))) :
    (max a (max b c) - max (min a b) (max (min a c) (min b c))) / 2
      ≤ (|a - a'| + |b - b'| + |c - c'|) / 2 := by
  obtain ⟨h1, h2, h3⟩ := top_twice h0
  have ha1 := le_abs_self (a - a'); have ha2 := neg_abs_le (a - a')
  have hb1 := le_abs_self (b - b'); have hb2 := neg_abs_le (b - b')
  have hc1 := le_abs_self (c - c'); have hc2 := neg_abs_le (c - c')
  have pa := abs_nonneg (a - a'); have pb := abs_nonneg (b - b'); have pc := abs_nonneg (c - c')
  have m1 : min a b ≤ max (min a b) (max (min a c) (min b c)) := le_max_left _ _
  have m2 : min a c ≤ max (min a b) (max (min a c) (min b c)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m3 : min b c ≤ max (min a b) (max (min a c) (min b c)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  generalize max (min a b) (max (min a c) (min b c)) = M at *
  suffices h : max a (max b c) ≤ M + (|a - a'| + |b - b'| + |c - c'|) by linarith
  refine max_le ?_ (max_le ?_ ?_)
  · rcases h1 with h | h
    · rcases min_cases a b with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at m1 <;> linarith
    · rcases min_cases a c with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at m2 <;> linarith
  · rcases h2 with h | h
    · rcases min_cases a b with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at m1 <;> linarith
    · rcases min_cases b c with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at m3 <;> linarith
  · rcases h3 with h | h
    · rcases min_cases a c with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at m2 <;> linarith
    · rcases min_cases b c with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at m3 <;> linarith

omit [Fintype V] in
/-- Pointwise: the defect of `d` is at most half the total change to any four-point (tree) `t`. -/
theorem fp_le_six (d t : V → V → ℝ) (x y z w : V) (ht : fp t x y z w = 0) :
    fp d x y z w ≤ six (fun u v => |d u v - t u v|) x y z w / 2 := by
  unfold fp at *
  have h0 : max (t x y + t z w) (max (t x z + t y w) (t x w + t y z)) =
      max (min (t x y + t z w) (t x z + t y w))
        (max (min (t x y + t z w) (t x w + t y z)) (min (t x z + t y w) (t x w + t y z))) := by
    have := ht; simp only at this; linarith
  refine (defect_perturb _ _ _ _ _ _ h0).trans ?_
  have key : ∀ p q r s : ℝ, |p + q - (r + s)| ≤ |p - r| + |q - s| := fun p q r s => by
    have : p + q - (r + s) = (p - r) + (q - s) := by ring
    rw [this]; exact abs_add_le _ _
  have h1 := key (d x y) (d z w) (t x y) (t z w)
  have h2 := key (d x z) (d y w) (t x z) (t y w)
  have h3 := key (d x w) (d y z) (t x w) (t y z)
  simp only [six]; linarith

/-- Summing six pairs over all quadruples: each pair is a uniform pair. -/
theorem sum_six (g : V → V → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, six g x y z w = 6 * (Fintype.card V : ℝ) ^ 2 * ∑ x, ∑ y, g x y := by
  simp only [six, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

/-- Average four-point defect over ordered quadruples. -/
noncomputable def avgFp (d : V → V → ℝ) : ℝ :=
  (∑ x, ∑ y, ∑ z, ∑ w, fp d x y z w) / (Fintype.card V : ℝ) ^ 4

/-- Average distance between two functions of pairs. -/
noncomputable def avgErr (d t : V → V → ℝ) : ℝ :=
  (∑ x, ∑ y, |d x y - t x y|) / (Fintype.card V : ℝ) ^ 2

/-- **Q7 lower bound.** If `t` satisfies the four-point condition (every tree metric does), then
the average four-point defect of `d` is at most three times the average error of `t`. -/
theorem avgFp_le_three_avgErr [Nonempty V] (d t : V → V → ℝ)
    (ht : ∀ x y z w, fp t x y z w = 0) : avgFp d ≤ 3 * avgErr d t := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ x, ∑ y, ∑ z, ∑ w, fp d x y z w ≤
      ∑ x, ∑ y, ∑ z, ∑ w, six (fun u v => |d u v - t u v|) x y z w / 2 :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ =>
      fp_le_six d t x y z w (ht x y z w)
  simp only [← sum_div] at h1
  rw [sum_six] at h1
  unfold avgFp avgErr
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

end Gilbert

#print axioms Gilbert.avgFp_le_three_avgErr
