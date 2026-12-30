module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section

/-! Finite unbiased independent rounding of real coefficients. Proves the
actual rounding distribution, cross-term cancellation, variance, and tail.
The later dyadic-shell/net argument is a separate step. -/
namespace Vu.StubbornRounding

open Finset
open scoped BigOperators
open Classical
noncomputable section

def rounded (v : ℝ) (b : Bool) : ℤ := if b then ⌊v⌋+1 else ⌊v⌋

def error (v : ℝ) (b : Bool) : ℝ := (rounded v b : ℝ)-v

def weight (v : ℝ) (b : Bool) : ℝ := if b then Int.fract v else 1-Int.fract v

lemma weight_nonneg (v : ℝ) (b : Bool) : 0 ≤ weight v b := by
  cases b <;> simp [weight, Int.fract_nonneg, (Int.fract_lt_one v).le]

lemma weight_sum (v : ℝ) : (∑ b : Bool, weight v b) = 1 := by
  rw [Fintype.sum_bool]
  simp [weight]

lemma error_true (v : ℝ) : error v true = 1-Int.fract v := by
  change ((⌊v⌋+1 : ℤ) : ℝ) - v = 1-(v-(⌊v⌋ : ℝ))
  rw [Int.cast_add, Int.cast_one]
  ring

lemma error_false (v : ℝ) : error v false = -Int.fract v := by
  change (⌊v⌋ : ℝ)-v = -(v-(⌊v⌋ : ℝ))
  ring

lemma error_abs_le (v : ℝ) (b : Bool) : |error v b| ≤ 1 := by
  have h0 := Int.fract_nonneg v
  have h1 := Int.fract_lt_one v
  cases b
  · rw [error_false, abs_neg, abs_of_nonneg h0]
    exact h1.le
  · rw [error_true, abs_of_nonneg (by linarith : 0 ≤ 1-Int.fract v)]
    linarith

lemma error_expect (v : ℝ) : (∑ b : Bool, weight v b * error v b) = 0 := by
  rw [Fintype.sum_bool]
  simp [weight, error_true, error_false]
  ring

lemma error_sq_expect (v : ℝ) : (∑ b : Bool, weight v b * (error v b)^2) ≤ 1/4 := by
  rw [Fintype.sum_bool]
  simp [weight, error_true, error_false]
  nlinarith [sq_nonneg (Int.fract v - 1/2)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def productWeight (v : ι → ℝ) (b : ι → Bool) : ℝ := ∏ i, weight (v i) (b i)

def expect (v : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ b, productWeight v b * f b

lemma productWeight_nonneg (v : ι → ℝ) (b : ι → Bool) : 0 ≤ productWeight v b :=
  prod_nonneg (fun i _ => weight_nonneg _ _)

lemma productWeight_sum (v : ι → ℝ) : (∑ b, productWeight v b) = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum]
  simp only [weight_sum, prod_const_one]

lemma expect_const (v : ι → ℝ) (c : ℝ) : expect v (fun _ => c) = c := by
  unfold expect
  rw [← sum_mul, productWeight_sum, one_mul]

lemma expect_prod (v : ι → ℝ) (f : ι → Bool → ℝ) :
    expect v (fun b => ∏ i, f i (b i)) = ∏ i, ∑ b : Bool, weight (v i) b * f i b := by
  unfold expect productWeight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib]

lemma expect_const_mul (v : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    expect v (fun b => c * f b) = c * expect v f := by
  unfold expect
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  ring

lemma expect_sum {α : Type*} [Fintype α] (v : ι → ℝ) (f : α → (ι → Bool) → ℝ) :
    expect v (fun b => ∑ i, f i b) = ∑ i, expect v (f i) := by
  unfold expect
  simp_rw [mul_sum]
  exact sum_comm

lemma factor_prod (i : ι) (f : Bool → ℝ) (b : ι → Bool) :
    (∏ j : ι, if j=i then f (b j) else 1) = f (b i) := by
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma expect_single (v : ι → ℝ) (i : ι) (f : Bool → ℝ) :
    expect v (fun b => f (b i)) = ∑ b : Bool, weight (v i) b * f b := by
  simp_rw [← factor_prod i f]
  rw [expect_prod v (fun j b => if j=i then f b else 1)]
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, weight]
  · simp

lemma expect_pair (v : ι → ℝ) (i j : ι) (hij : i ≠ j) (f g : Bool → ℝ) :
    expect v (fun b => f (b i) * g (b j)) =
      (∑ b : Bool, weight (v i) b * f b) * (∑ b : Bool, weight (v j) b * g b) := by
  have hfun (b : ι → Bool) : f (b i) * g (b j) = ∏ l : ι,
      (if l=i then f (b l) else 1) * (if l=j then g (b l) else 1) := by
    rw [prod_mul_distrib, factor_prod i f, factor_prod j g]
  simp_rw [hfun]
  rw [expect_prod v (fun l b => (if l=i then f b else 1) * (if l=j then g b else 1))]
  have hloc (l : ι) :
      (∑ b : Bool, weight (v l) b * ((if l=i then f b else 1) * (if l=j then g b else 1))) =
      (if l=i then ∑ b : Bool, weight (v i) b * f b else 1) *
      (if l=j then ∑ b : Bool, weight (v j) b * g b else 1) := by
    by_cases hli : l=i
    · subst l
      simp [hij]
    · by_cases hlj : l=j
      · subst l
        simp [hli]
      · simp [hli,hlj,weight]
  simp_rw [hloc]
  rw [prod_mul_distrib]
  congr 1
  · rw [prod_eq_single i]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  · rw [prod_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp

lemma rounding_pair_zero (v c : ι → ℝ) (i j : ι) (hij : i ≠ j) :
    expect v (fun b => (c i * error (v i) (b i)) * (c j * error (v j) (b j))) = 0 := by
  rw [expect_pair v i j hij (fun b => c i * error (v i) b) (fun b => c j * error (v j) b)]
  have hz (l : ι) : (∑ b : Bool, weight (v l) b * (c l * error (v l) b)) = 0 := by
    calc
      _ = c l * (∑ b : Bool, weight (v l) b * error (v l) b) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        ring
      _ = 0 := by rw [error_expect, mul_zero]
  rw [hz i, hz j, mul_zero]

lemma rounding_single_sq (v c : ι → ℝ) (i : ι) :
    expect v (fun b => (c i * error (v i) (b i))^2) ≤ (c i)^2 / 4 := by
  rw [expect_single v i (fun b => (c i * error (v i) b)^2)]
  calc
    _ = (c i)^2 * (∑ b : Bool, weight (v i) b * (error (v i) b)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ (c i)^2 * (1/4) := mul_le_mul_of_nonneg_left (error_sq_expect _) (sq_nonneg _)
    _ = (c i)^2 / 4 := by ring

theorem rounding_variance (v c : ι → ℝ) :
    expect v (fun b => (∑ i, c i * error (v i) (b i))^2) ≤
      (1/4) * ∑ i, (c i)^2 := by
  have hexp (b : ι → Bool) : (∑ i, c i * error (v i) (b i))^2 =
      ∑ i : ι, ∑ j : ι, (c i * error (v i) (b i)) * (c j * error (v j) (b j)) := by
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  simp_rw [hexp, expect_sum]
  calc
    _ = ∑ i : ι, expect v (fun b => (c i * error (v i) (b i))^2) := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · simp [pow_two]
      · intro j _ hj
        exact rounding_pair_zero v c i j (Ne.symm hj)
      · simp
    _ ≤ ∑ i : ι, (c i)^2/4 := sum_le_sum (fun i _ => rounding_single_sq v c i)
    _ = (1/4) * ∑ i, (c i)^2 := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring

def eventProb (v : ι → ℝ) (P : (ι → Bool) → Prop) : ℝ :=
  expect v (fun b => if P b then 1 else 0)

lemma expect_mono (v : ι → ℝ) {f g : (ι → Bool) → ℝ} (h : ∀ b, f b ≤ g b) :
    expect v f ≤ expect v g :=
  sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (productWeight_nonneg _ _))

lemma chebyshev_finite (v : ι → ℝ) (X : (ι → Bool) → ℝ) (a : ℝ) (ha : 0<a) :
    eventProb v (fun b => a < |X b|) ≤ expect v (fun b => (X b)^2)/a^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  unfold eventProb
  rw [mul_comm, ← expect_const_mul]
  apply expect_mono
  intro b
  by_cases h : a < |X b|
  · simp [h]
    nlinarith [sq_abs (X b), sq_nonneg (|X b|-a)]
  · simp [h, sq_nonneg (X b)]

theorem rounding_tail (v c : ι → ℝ) (a : ℝ) (ha : 0<a) :
    eventProb v (fun b => a < |∑ i, c i * error (v i) (b i)|) ≤
      ((1/4) * ∑ i, (c i)^2)/a^2 := by
  exact (chebyshev_finite v _ a ha).trans
    (div_le_div_of_nonneg_right (rounding_variance v c) (sq_nonneg a))

#print axioms error_abs_le
#print axioms rounding_variance
#print axioms rounding_tail
end
end Vu.StubbornRounding
