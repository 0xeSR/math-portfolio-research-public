import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Vu
open Finset
variable {ι κ X : Type}

private theorem mul_sum (s : Finset ι) (a : ι → ℝ) (r : ℝ) :
    r * (∑ i ∈ s, a i) = ∑ i ∈ s, r * a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, mul_add]

private theorem sum_mul (s : Finset ι) (a : ι → ℝ) (r : ℝ) :
    (∑ i ∈ s, a i) * r = ∑ i ∈ s, a i * r := by
  simp only [mul_comm _ r, mul_sum]

/-- Weighted square bound for arbitrary finite families, proved by the
two-index sum of the elementary square inequalities. -/
theorem square_sum (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  have h : ∑ i ∈ s, ∑ j ∈ s, (2 * a i) * a j ≤
      ∑ i ∈ s, ∑ j ∈ s, (a i ^ 2 + a j ^ 2) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h := sq_nonneg (a i - a j)
    grind
  simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  grind

/-- At a given height, lower-dimensional nets are used one layer at a time.
The functional J integrates on a slice. Only monotonicity and the indicated
finite additivity and scaling instance are needed. -/
theorem layer_energy
    (s : Finset ι) (f : ι → X → ℝ) (w W N : X → ℝ) (J : (X → ℝ) → ℝ)
    (b c : ℝ) (cost : ι → ℝ)
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x)
    (cover : ∀ x, 0 ≤ N x ∧ N x ≤ ∑ i ∈ s, f i x)
    (transfer : ∀ x, N x ≠ 0 → W x ≤ b * w x)
    (mono : (∀ x, W x * (N x)^2 ≤ b * (s.card : ℝ) * ∑ i ∈ s, w x * (f i x)^2) →
      J (fun x => W x * (N x)^2) ≤
      J (fun x => b * (s.card : ℝ) * ∑ i ∈ s, w x * (f i x)^2))
    (lin : J (fun x => b * (s.card : ℝ) * ∑ i ∈ s, w x * (f i x)^2) =
        b * (s.card : ℝ) * ∑ i ∈ s, J (fun x => w x * (f i x)^2))
    (ih : ∀ i ∈ s, J (fun x => w x * (f i x)^2) ≤ c * cost i) :
    J (fun x => W x * (N x)^2) ≤ b * (s.card : ℝ) * (c * ∑ i ∈ s, cost i) := by
  have hn : 0 ≤ (s.card : ℝ) := by exact Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left (sum_le_sum ih) (mul_nonneg hb hn)
  rw [← mul_sum, ← lin] at h
  refine le_trans (mono ?_) h
  intro x
  rw [← mul_sum]
  have hs := square_sum s (fun i => f i x)
  have hc := cover x
  have hsq : N x ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i x)^2 :=
    le_trans (pow_le_pow_left₀ hc.1 hc.2 2) hs
  by_cases hz : N x = 0
  · have ha := mul_le_mul_of_nonneg_left hsq (mul_nonneg hb (hw x))
    grind
  · have ha := mul_le_mul_of_nonneg_left hsq (mul_nonneg hb (hw x))
    have hd := mul_le_mul_of_nonneg_right (transfer x hz) (sq_nonneg (N x))
    grind

/-- If each cluster gets a distinct label in each occupied layer, the
sum of the layer sizes is exactly the number of input slices. -/
theorem layer_count [DecidableEq κ] (s : Finset ι) (t : Finset κ) (label : ι → κ)
    (h : ∀ i ∈ s, label i ∈ t) :
    ∑ j ∈ t, (s.filter (fun i => label i = j)).card = s.card := by
  classical
  have eq (j : κ) : (s.filter (fun i => label i = j)).card =
      ∑ i ∈ s, if label i = j then 1 else 0 := by
    rw [← sum_filter]; simp
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ s, 1 := sum_congr rfl (fun i hi => by
      rw [← sum_filter]
      have he : t.filter (fun j => label i = j) = {label i} := by
        ext; simp; have := h i hi; grind
      simp [he])
    _ = _ := by simp

end Vu
#print axioms Vu.layer_energy
#print axioms Vu.layer_count

namespace Vu
open Finset

/-- Uniform geometric-sum estimate for the two dyadic parameters.
B is the common factor in the L2 norm estimates, q the norm decay ratio. -/
private theorem geom (q : ℝ) (n : ℕ) :
    (1-q) * (∑ i ∈ range n, q^i) = 1 - q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    grind

theorem dyadic_norm (q B : ℝ) (n m : ℕ) (F : ℕ → ℕ → ℝ)
    (hq : 0 ≤ q) (hq' : q < 1) (hB : 0 ≤ B)
    (hF : ∀ i j : ℕ, F i j ≤ B * q^i * q^j) :
    (1-q)^2 * (∑ i ∈ range n, ∑ j ∈ range m, F i j) ≤ B := by
  have hp : 0 ≤ 1-q := by grind
  have h1 : ∀ i, (1-q) * (∑ j ∈ range m, F i j) ≤ B * q^i := by
    intro i
    have h := sum_le_sum (s := range m) (fun j _ => hF i j)
    rw [← mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left h hp
    rw [mul_left_comm (1-q) (B*q^i), geom] at h'
    apply le_trans h'
    exact mul_le_of_le_one_right (mul_nonneg hB (pow_nonneg hq _))
      (sub_le_self _ (pow_nonneg hq _))
  have h := sum_le_sum (s := range n) (fun i _ => h1 i)
  rw [← mul_sum, ← mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left h hp
  rw [← mul_assoc, ← pow_two, mul_left_comm (1-q) B, geom] at h'
  exact le_trans h' (mul_le_of_le_one_right hB (sub_le_self _ (pow_nonneg hq _)))

/-- Exponent bookkeeping for one arbitrary step. The premise d+1 < 4^d
is discharged below for every positive integral dimension. -/
theorem decay (D T : ℝ) (hd : 0 < D) (ht : D < T) :
    0 < 1 - (1 - 2 / D) - 2 / T := by
  have h := (div_lt_div_iff₀ (show 0 < T by grind) hd).2
    (show (2:ℝ)*D < 2*T by grind)
  grind

theorem power_gap (d : ℕ) (hd : 0 < d) : (d : ℝ)+1 < 4^d := by
  induction d with
  | zero => grind
  | succ d ih =>
    cases d with
    | zero => simp; grind
    | succ d =>
      have := ih (by grind)
      rw [pow_succ, Nat.cast_succ]
      have nn : 0 ≤ ((d+1:ℕ) : ℝ) := Nat.cast_nonneg _
      grind

theorem all_dimensions (d : ℕ) (hd : 0 < d) :
    0 < 1 - (1 - 2 / ((d:ℝ)+1)) - 2 / (4:ℝ)^d := by
  have hn := (Nat.cast_nonneg (α := ℝ) d)
  exact decay _ _ (by grind) (power_gap d hd)

theorem rates :
    (1/2 - 1/(2+1/(4:ℝ)^6) = 1/16386) ∧
    (1/2 - 1/(2+1/(4:ℝ)^7) = 1/65538) ∧
    (1/2 - 1/(2+1/(4:ℝ)^6) > 0) ∧
    (1/2 - 1/(2+1/(4:ℝ)^7) > 0) := by
  grind

end Vu
#print axioms Vu.dyadic_norm
#print axioms Vu.all_dimensions
#print axioms Vu.rates

namespace Vu
/-- Transfer before raising to the small power e. The normalized variables
are x = ambient mass / s, y = slice mass / a, and t = delta * r.
The lower bound t*y^2 <= C*x is the normalized lift. -/
theorem weight_transfer (x y t C : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (lift : t * y^2 ≤ C * x) :
    1 / x ≤ (C / t) * (1 / y)^2 := by
  rw [div_pow, one_pow, div_mul_div_comm, mul_one]
  exact (div_le_div_iff₀ hx (mul_pos ht (pow_pos hy 2))).2 (by grind)

/-- Fubini step after integrating the bound against the slice count.
J is the integrated class energy, F groups the constants and the cost
of repetitions and weight transfer. No division by the width is needed. -/
theorem class_cost (J F a H m δ W r s : ℝ)
    (hf : 0 ≤ F) (ha : 0 ≤ a) (hfib : J ≤ F * a * H)
    (htime : H ≤ m * δ * W) (hvol : a * W = r * s) :
    J ≤ F * (δ * r) * m * s := by
  have hi := mul_le_mul_of_nonneg_left htime (mul_nonneg hf ha)
  have he := congrArg (fun t : ℝ => F * δ * m * t) hvol
  grind

/-- Cauchy-Schwarz with the active width count paid by the extra weight. -/
theorem join_widths {ι : Type} (s : Finset ι) (a : ι → ℝ) (w C : ℝ)
    (hw : 0 ≤ w) (h : (s.card : ℝ) ≤ C * w) :
    w * (∑ i ∈ s, a i)^2 ≤ C * w^2 * (∑ i ∈ s, a i ^ 2) := by
  have hp : 0 ≤ ∑ i ∈ s, (a i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hs := le_trans (square_sum s a) (mul_le_mul_of_nonneg_right h hp)
  have := mul_le_mul_of_nonneg_left hs hw
  grind

end Vu
#print axioms Vu.weight_transfer
#print axioms Vu.class_cost
#print axioms Vu.join_widths

namespace Vu
/-- The integrated paper uses the elementary wet-volume upper bound
instead of the sharp one. Its exponent margin must be checked separately. -/
theorem elementary_margin (d : ℕ) (hd : 0 < d) :
    0 < 1 - (1 - 1 / (d:ℝ)) - 2 / (4:ℝ)^d := by
  have stronger (k : ℕ) (hk : 0 < k) : 2*(k:ℝ) < 4^k := by
    induction k with
    | zero => grind
    | succ k ih =>
      cases k with
      | zero => simp; grind
      | succ k =>
        have := ih (by grind)
        have nn := (Nat.cast_nonneg (α := ℝ) (k+1))
        rw [pow_succ, Nat.cast_succ]
        grind
  have h := stronger d hd
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have := (div_lt_div_iff₀ (show 0 < (4:ℝ)^d by grind) dp).2
    (show 2*(d:ℝ) < 1*4^d by grind)
  grind

/-- Factor in the row-sum error and its comparison with the fixed-size
coupling exponent. -/
theorem coupling_rate (d : ℕ) (hd : 0 < d) :
    0 < 1/2 - 1/(2+1/(4:ℝ)^d) ∧
    1/2 - 1/(2+1/(4:ℝ)^d) ≤ 1/(2*(d:ℝ)) := by
  let r := 1 / (4:ℝ)^d
  have hp : 0 < (4:ℝ)^d := pow_pos (by grind) d
  have hr : 0 < r := div_pos (by grind) hp
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hg := power_gap d hd
  have hrd : r * (d:ℝ) ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 4^d by grind) hr.le
    have : r * 4^d = 1 := div_mul_cancel₀ _ hp.ne'
    grind
  have h2 : 0 < 2+r := by grind
  have he : 1/2 - 1/(2+r) = r / (2*(2+r)) := by
    apply (eq_div_iff (by grind : (2:ℝ)*(2+r) ≠ 0)).2
    have ht := div_mul_cancel₀ (1:ℝ) h2.ne'
    grind
  change 0 < 1/2 - 1/(2+r) ∧ 1/2 - 1/(2+r) ≤ 1/(2*(d:ℝ))
  rw [he]
  exact ⟨div_pos hr (by grind), (div_le_div_iff₀ (by grind) (by grind)).2 (by grind)⟩
end Vu
#print axioms Vu.elementary_margin
#print axioms Vu.coupling_rate
