import Mathlib

/-! # Scaling exponents (Armstrong–Sirakov–Smart, arXiv 0910.4002, Section 4)

The last part of the proof of `(1 + α - k)(1 + β - k) ≥ 1` in the manuscript `scaling_exponents`, `k = (n-2) λ/Λ`,
and the answer to the question.  The hypothesis `h5` is inequality (5) there, at the matrix `a`; it comes from the
theorem on sums for viscosity solutions, which is not checked here.
-/

namespace ScalingExponents

/-- From a quadratic inequality for all `t > 0` to the product inequality. -/
theorem product_ge_one {a b A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ t > 0, 2 * t * √(A * B) ≤ a * A + t ^ 2 * (b * B)) : 0 < a ∧ 0 < b ∧ 1 ≤ a * b := by
  have hs : 0 < √(A * B) := Real.sqrt_pos.2 (mul_pos hA hB)
  have hsq : √(A * B) ^ 2 = A * B := Real.sq_sqrt (mul_pos hA hB).le
  set s := √(A * B)
  have ha : 0 < a := by
    by_contra hcon
    push Not at hcon
    -- small `t`
    have hd : 0 < |b| * B + 1 := by positivity
    have h1 := h (s / (|b| * B + 1)) (by positivity)
    have h2 : a * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon hA.le
    have h3 : b * B ≤ |b| * B + 1 := by nlinarith [le_abs_self b]
    have h4 : (s / (|b| * B + 1)) ^ 2 * (b * B) ≤ s ^ 2 / (|b| * B + 1) := by
      rw [div_pow]
      calc s ^ 2 / (|b| * B + 1) ^ 2 * (b * B) ≤ s ^ 2 / (|b| * B + 1) ^ 2 * (|b| * B + 1) := by gcongr
        _ = s ^ 2 / (|b| * B + 1) := by field_simp
    have h5 : 2 * (s / (|b| * B + 1)) * s = 2 * (s ^ 2 / (|b| * B + 1)) := by ring
    have h6 : 0 < s ^ 2 / (|b| * B + 1) := by positivity
    linarith
  have hb : 0 < b := by
    by_contra hcon
    push Not at hcon
    -- large `t`
    have h1 := h ((a * A + 1) / s) (by positivity)
    have h2 : ((a * A + 1) / s) ^ 2 * (b * B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hcon hB.le)
    have h3 : 2 * ((a * A + 1) / s) * s = 2 * (a * A + 1) := by field_simp
    have h4 : 0 < a * A := mul_pos ha hA
    linarith
  refine ⟨ha, hb, ?_⟩
  -- `t = s / (b B)`
  have h1 := h (s / (b * B)) (by positivity)
  have h2 : 2 * (s / (b * B)) * s = 2 * (A / b) := by
    rw [show 2 * (s / (b * B)) * s = 2 * (s ^ 2 / (b * B)) by ring, hsq]; field_simp
  have h3 : (s / (b * B)) ^ 2 * (b * B) = A / b := by rw [div_pow, hsq]; field_simp
  rw [h2, h3] at h1
  have h4 : A / b ≤ a * A := by linarith
  rw [div_le_iff₀ hb] at h4
  nlinarith

/-- The step from inequality (5) to the theorem.  `P = |p|²`, `Q = |q|²`, `A = p·ap`, `B = q·aq`, `T` is the trace of
`a` on the orthogonal complement of the plane, `w₁, w₂` are the lengths of the two projections, `ω` is their inner
product and `c = x·y/|x∧y|²`. -/
theorem from_inequality_five {α β lam Lam m A B P Q T w₁ w₂ ω c : ℝ} (hlam : 0 < lam) (hL : lam ≤ Lam) (hm : 0 ≤ m)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B) (hAP : A ≤ Lam * P) (hBQ : B ≤ Lam * Q)
    (hT₁ : m * lam + w₁ ^ 2 / A ≤ T) (hT₂ : m * lam + w₂ ^ 2 / B ≤ T)
    (hω : |ω| ≤ w₁ * w₂) (hc : |c| ≤ √P * √Q)
    (h5 : ∀ t > 0, 2 * t * √(A * B) + (P + t ^ 2 * Q) * T + 2 * t * c * (ω / √(A * B)) ≤
      (1 + α) * A + t ^ 2 * ((1 + β) * B)) :
    0 < 1 + α - m * lam / Lam ∧ 0 < 1 + β - m * lam / Lam ∧
      1 ≤ (1 + α - m * lam / Lam) * (1 + β - m * lam / Lam) := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hL
  refine product_ge_one hA hB fun t ht => ?_
  have h := h5 t ht
  have hs : 0 < √(A * B) := Real.sqrt_pos.2 (mul_pos hA hB)
  have hsAB : √(A * B) = √A * √B := Real.sqrt_mul hA.le B
  have hsA : 0 < √A := Real.sqrt_pos.2 hA
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  -- the last term is compensated by the trace
  set u := √P * (w₁ / √A) with hu
  set v := t * √Q * (w₂ / √B) with hv
  have hu2 : u ^ 2 = P * (w₁ ^ 2 / A) := by rw [hu, mul_pow, div_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hA.le]
  have hv2 : v ^ 2 = t ^ 2 * Q * (w₂ ^ 2 / B) := by
    rw [hv, mul_pow, mul_pow, div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hB.le]
  have huv : -(2 * t * c * (ω / √(A * B))) ≤ 2 * u * v := by
    have h1 : -(c * ω) ≤ √P * √Q * (w₁ * w₂) := by
      calc -(c * ω) ≤ |c * ω| := neg_le_abs _
        _ = |c| * |ω| := abs_mul _ _
        _ ≤ √P * √Q * (w₁ * w₂) := mul_le_mul hc hω (abs_nonneg _) (by positivity)
    have h2 : -(2 * t * c * (ω / √(A * B))) = 2 * t / √(A * B) * (-(c * ω)) := by ring
    have h3 : 2 * u * v = 2 * t / √(A * B) * (√P * √Q * (w₁ * w₂)) := by rw [hu, hv, hsAB]; field_simp
    rw [h2, h3]; gcongr
  have hPT : P * (m * lam) + u ^ 2 ≤ P * T := by rw [hu2, ← mul_add]; gcongr
  have hQT : t ^ 2 * Q * (m * lam) + v ^ 2 ≤ t ^ 2 * Q * T := by rw [hv2, ← mul_add]; gcongr
  have hsum : (P + t ^ 2 * Q) * (m * lam) ≤ (P + t ^ 2 * Q) * T + 2 * t * c * (ω / √(A * B)) := by
    nlinarith [sq_nonneg (u - v)]
  have hk0 : 0 ≤ m * lam / Lam := by positivity
  have h1 : m * lam / Lam * A ≤ P * (m * lam) := by
    calc m * lam / Lam * A ≤ m * lam / Lam * (Lam * P) := by gcongr
      _ = P * (m * lam) := by field_simp
  have h2 : m * lam / Lam * B ≤ Q * (m * lam) := by
    calc m * lam / Lam * B ≤ m * lam / Lam * (Lam * Q) := by gcongr
      _ = Q * (m * lam) := by field_simp
  have h3 : t ^ 2 * (m * lam / Lam * B) ≤ t ^ 2 * (Q * (m * lam)) := by gcongr
  nlinarith

/-- **The answer to the question:** the inequality excludes that both exponents are smaller than `k`; in particular they
are not both negative. -/
theorem not_both_small {α β k : ℝ} (h1 : 0 < 1 + α - k) (_h2 : 0 < 1 + β - k) (h : 1 ≤ (1 + α - k) * (1 + β - k)) :
    k ≤ max α β := by
  by_contra hcon
  push Not at hcon
  have ha := (le_max_left α β).trans_lt hcon
  have hb := (le_max_right α β).trans_lt hcon
  nlinarith

end ScalingExponents

#print axioms ScalingExponents.from_inequality_five
#print axioms ScalingExponents.not_both_small
