import Mathlib

/-! # Apollonian curves (Levine–Pegden–Smart, arXiv 1208.4839, Problem 2)

In affine coordinates an Apollonian curve is `B(t) = (X t, Y t)`, `0 ≤ t ≤ 1`, with
`B(t/2) = (1/3) L B(t)` and `B((1+t)/2) = (1/3) ((2,1) + R B(t))`, where `L = (1 1; 0 1)`, `R = (1 0; 1 1)`,
and `B(1) = (1,1)`.

* `curve_of_G`      : the distribution function `G` of the manuscript gives such a curve
* `no_polynomial`   : a polynomial in two variables that vanishes on a piece of the curve (more than one
                      parameter value) is zero.
-/

open MvPolynomial Filter Topology Set

namespace ApollonianCurve

/-- the self-similarity relations of the curve -/
structure IsCurve (X Y : ℝ → ℝ) : Prop where
  leftX : ∀ t ∈ Icc (0:ℝ) 1, X (t / 2) = (X t + Y t) / 3
  leftY : ∀ t ∈ Icc (0:ℝ) 1, Y (t / 2) = Y t / 3
  rightX : ∀ t ∈ Icc (0:ℝ) 1, X ((1 + t) / 2) = (2 + X t) / 3
  rightY : ∀ t ∈ Icc (0:ℝ) 1, Y ((1 + t) / 2) = (1 + X t + Y t) / 3
  oneX : X 1 = 1
  oneY : Y 1 = 1

/-- The functions `X t = 2 G(1+t) - 1`, `Y t = 2 G t` satisfy the relations if `G` satisfies the functional
equation of the distribution function of `∑ E_j 2^{-j}`, `E_j` uniform on `{0,1,2}`. -/
theorem curve_of_G (G : ℝ → ℝ) (h0 : ∀ x ≤ 0, G x = 0) (h2 : ∀ x ≥ 2, G x = 1) (h1 : G 1 = 1 / 2)
    (hG : ∀ x, 3 * G x = G (2 * x) + G (2 * x - 1) + G (2 * x - 2)) :
    IsCurve (fun t => 2 * G (1 + t) - 1) (fun t => 2 * G t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · have h := hG (1 + t / 2)
    rw [show 2 * (1 + t / 2) = 2 + t by ring, show 2 + t - 1 = 1 + t by ring, show 2 + t - 2 = t by ring,
      h2 (2 + t) (by linarith [ht.1])] at h
    show _ = _; linarith
  · have h := hG (t / 2)
    rw [show 2 * (t / 2) = t by ring, h0 (t - 1) (by linarith [ht.2]), h0 (t - 2) (by linarith [ht.2])] at h
    show _ = _; linarith
  · have h := hG (1 + (1 + t) / 2)
    rw [show 2 * (1 + (1 + t) / 2) = 3 + t by ring, show 3 + t - 1 = 2 + t by ring, show 3 + t - 2 = 1 + t by ring,
      h2 (3 + t) (by linarith [ht.1]), h2 (2 + t) (by linarith [ht.1])] at h
    show _ = _; linarith
  · have h := hG ((1 + t) / 2)
    rw [show 2 * ((1 + t) / 2) = 1 + t by ring, show 1 + t - 1 = t by ring, show 1 + t - 2 = t - 1 by ring,
      h0 (t - 1) (by linarith [ht.2])] at h
    show _ = _; linarith
  · show 2 * G (1 + 1) - 1 = 1; rw [h2 (1 + 1) (by norm_num)]; norm_num
  · show 2 * G 1 = 1; rw [h1]; norm_num

lemma pt {X Y : ℝ → ℝ} (h : IsCurve X Y) (j : ℕ) :
    X ((1 / 2) ^ j) = (j + 1) / 3 ^ j ∧ Y ((1 / 2) ^ j) = 1 / 3 ^ j := by
  induction j with
  | zero => simp [h.oneX, h.oneY]
  | succ j ih =>
    have hm : ((1:ℝ) / 2) ^ j ∈ Icc (0:ℝ) 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have he : ((1:ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
    rw [he, h.leftX _ hm, h.leftY _ hm, ih.1, ih.2]
    constructor
    · push_cast; rw [pow_succ]; field_simp
    · rw [pow_succ]; field_simp

/-- a polynomial with limit zero along the positive integers is zero -/
lemma poly_zero_of_tendsto (P : Polynomial ℝ) (h : Tendsto (fun j : ℕ => P.eval ((j:ℝ) + 1)) atTop (𝓝 0)) : P = 0 := by
  have hcast : Tendsto (fun j : ℕ => (j:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  by_cases hd : 0 < P.degree
  · have h1 := (Polynomial.abs_tendsto_atTop hd).comp hcast
    have h2 : Tendsto (fun j : ℕ => |P.eval ((j:ℝ) + 1)|) atTop (𝓝 0) := by simpa using h.abs
    exact absurd h1 (not_tendsto_atTop_of_tendsto_nhds h2)
  · have hc := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)
    rw [hc] at h ⊢
    simp only [Polynomial.eval_C] at h
    rw [tendsto_nhds_unique tendsto_const_nhds h, Polynomial.C_0]

/-- exponentials beat polynomials -/
lemma exp_beats (P : Polynomial ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun j : ℕ => P.eval ((j:ℝ) + 1) * ((1 / 3 : ℝ) ^ j) ^ m) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add, add_mul] using hp.add hq
  | monomial k a =>
    have h3 : (1:ℝ) < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
    have h := (tendsto_pow_const_div_const_pow_of_one_lt k h3).comp (tendsto_add_atTop_nat 1)
    have h' := h.const_mul (a * 3 ^ m)
    rw [mul_zero] at h'
    refine h'.congr fun j => ?_
    simp only [Function.comp, Polynomial.eval_monomial]
    push_cast
    rw [pow_succ ((3:ℝ) ^ m) j, one_div, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j m]
    field_simp

/-- the part of degree `d`, as a polynomial in the first variable -/
noncomputable def part (F : MvPolynomial (Fin 2) ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ m ∈ F.support.filter fun m => m 0 + m 1 = d, Polynomial.monomial (m 0) (F.coeff m)

lemma eval_eq_sum (F : MvPolynomial (Fin 2) ℝ) (N : ℕ) (hN : ∀ m ∈ F.support, m 0 + m 1 < N) (t s : ℝ) :
    eval ![s * t, s] F = ∑ d ∈ Finset.range N, (part F d).eval t * s ^ d := by
  rw [MvPolynomial.eval_eq']
  have h1 : ∀ d ∈ Finset.range N, (part F d).eval t * s ^ d =
      ∑ m ∈ F.support.filter fun m => m 0 + m 1 = d, F.coeff m * ∏ i, (![s * t, s] : Fin 2 → ℝ) i ^ m i := by
    intro d _
    rw [part, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← (Finset.mem_filter.1 hm).2, Polynomial.eval_monomial, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]; ring
  rw [Finset.sum_congr rfl h1]
  exact (Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_range.2 (hN m hm)) _).symm

lemma zero_of_parts (F : MvPolynomial (Fin 2) ℝ) (h : ∀ d, part F d = 0) : F = 0 := by
  by_contra hF
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have hmem : m ∈ F.support := MvPolynomial.mem_support_iff.2 hm
  have h1 : (part F (m 0 + m 1)).coeff (m 0) = 0 := by rw [h]; simp
  simp only [part, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply] at h1
  have hmf : m ∈ F.support.filter fun x => x 0 + x 1 = m 0 + m 1 := Finset.mem_filter.2 ⟨hmem, rfl⟩
  have h2 := Finset.sum_eq_single_of_mem (f := fun x : Fin 2 →₀ ℕ => if m 0 = x 0 then F.coeff x else 0) m hmf
    (fun m' hm' hne => by
      have h2 := (Finset.mem_filter.1 hm').2
      refine ite_eq_right fun h0 => hne ?_
      ext i; fin_cases i
      · exact h0.symm
      · show m' 1 = m 1; omega)
  rw [h1] at h2
  simp only [ite_true] at h2
  exact hm h2.symm

/-- a polynomial that vanishes at the points `3^{-j} (j+1, 1)` is zero -/
theorem zero_of_points (F : MvPolynomial (Fin 2) ℝ)
    (h : ∀ j : ℕ, eval ![((j:ℝ) + 1) / 3 ^ j, 1 / 3 ^ j] F = 0) : F = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ∈ F.support, m 0 + m 1 < N :=
    ⟨F.support.sup (fun m => m 0 + m 1) + 1, fun m hm =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m 1) hm)⟩
  have hsum : ∀ j : ℕ, ∑ d ∈ Finset.range N, (part F d).eval ((j:ℝ) + 1) * ((1 / 3 : ℝ) ^ j) ^ d = 0 := by
    intro j
    rw [← eval_eq_sum F N hN, ← h j]
    congr 2
    ext i; fin_cases i
    · simp; field_simp
    · simp
  apply zero_of_parts
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hd : N ≤ d
    · rw [part, Finset.filter_eq_empty_iff.2 (fun m hm => by have := hN m hm; omega), Finset.sum_empty]
    push Not at hd
    apply poly_zero_of_tendsto
    have h1 : ∀ j : ℕ, (part F d).eval ((j:ℝ) + 1) =
        -∑ i ∈ Finset.range N, if d < i then (part F i).eval ((j:ℝ) + 1) * ((1 / 3 : ℝ) ^ j) ^ (i - d) else 0 := by
      intro j
      have hs : ((1 / 3 : ℝ) ^ j) ^ d ≠ 0 := by positivity
      have h2 := hsum j
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hd)] at h2
      have h3 : ∑ i ∈ (Finset.range N).erase d, (part F i).eval ((j:ℝ) + 1) * ((1 / 3 : ℝ) ^ j) ^ i =
          (∑ i ∈ Finset.range N, if d < i then (part F i).eval ((j:ℝ) + 1) * ((1 / 3 : ℝ) ^ j) ^ (i - d) else 0) *
            ((1 / 3 : ℝ) ^ j) ^ d := by
        rw [Finset.sum_mul, ← Finset.sum_erase_add (Finset.range N) _ (Finset.mem_range.2 hd)]
        simp only [lt_irrefl, ite_false, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases hdi : d < i
        · rw [ite_eq_left hdi, mul_assoc, ← pow_add, Nat.sub_add_cancel hdi.le]
        · have : i < d := lt_of_le_of_ne (not_lt.1 hdi) (Finset.ne_of_mem_erase hi)
          rw [ih i this, ite_eq_right hdi]; simp
      rw [h3, ← add_mul] at h2
      have := (mul_eq_zero.1 h2).resolve_right hs
      linarith
    simp only [h1]
    have h4 : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range N,
        if d < i then (part F i).eval ((j:ℝ) + 1) * ((1 / 3 : ℝ) ^ j) ^ (i - d) else 0) atTop
        (𝓝 (∑ _i ∈ Finset.range N, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hdi : d < i
      · simp only [hdi, ite_true]; exact exp_beats _ _ (by omega)
      · simp only [hdi, ite_false]; exact tendsto_const_nhds
    simpa using h4.neg

lemma eval_subst (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    eval x (aeval g F) = eval (fun i => eval x (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- substitution of invertible affine functions -/
lemma zero_of_subst (F : MvPolynomial (Fin 2) ℝ) (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (inv : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hinv : ∀ x i, eval (inv x) (g i) = x i) (h : aeval g F = 0) : F = 0 := by
  apply MvPolynomial.funext
  intro x
  have h1 := congrArg (eval (inv x)) h
  rw [map_zero, eval_subst] at h1
  rw [map_zero, ← h1]
  simp only [hinv]

lemma no_polynomial_dyadic {X' Y' : ℝ → ℝ} (hc : IsCurve X' Y') (n : ℕ) : ∀ i : ℕ, i < 2 ^ n →
    ∀ F : MvPolynomial (Fin 2) ℝ, (∀ t ∈ Icc ((i:ℝ) / 2 ^ n) ((i + 1) / 2 ^ n), eval ![X' t, Y' t] F = 0) → F = 0 := by
  induction n with
  | zero =>
    intro i hi F hF
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    apply zero_of_points
    intro j
    have := hF ((1 / 2) ^ j) ⟨by simp, by simpa using pow_le_one₀ (n := j) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)⟩
    rwa [(pt hc j).1, (pt hc j).2] at this
  | succ n ih =>
    intro i hi F hF
    have h2n : (0:ℝ) < 2 ^ n := by positivity
    -- it is enough to show that `F ∘ T` vanishes on the piece `[k/2^n, (k+1)/2^n]`, `T` one of the two affine maps
    have mem : ∀ k : ℕ, k < 2 ^ n → ∀ t ∈ Icc ((k:ℝ) / 2 ^ n) ((k + 1) / 2 ^ n), t ∈ Icc (0:ℝ) 1 := by
      intro k hk t ht
      refine ⟨le_trans (by positivity) ht.1, ht.2.trans ?_⟩
      rw [div_le_one h2n]; exact_mod_cast hk
    by_cases hin : i < 2 ^ n
    · refine zero_of_subst F ![C (1 / 3) * (X 0 + X 1), C (1 / 3) * X 1] (fun x => ![3 * x 0 - 3 * x 1, 3 * x 1])
        (fun x i => by fin_cases i <;> simp) (ih i hin _ fun t ht => ?_)
      have ht01 := mem i hin t ht
      have h1 := hF (t / 2) ⟨by rw [pow_succ, ← div_div]; linarith [ht.1], by rw [pow_succ, ← div_div]; linarith [ht.2]⟩
      rw [hc.leftX t ht01, hc.leftY t ht01] at h1
      rw [eval_subst, ← h1]
      congr 2
      ext i; fin_cases i <;> (simp; ring)
    · push Not at hin
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hin
      have hk : k < 2 ^ n := by rw [pow_succ] at hi; omega
      refine zero_of_subst F ![C (1 / 3) * (C 2 + X 0), C (1 / 3) * (C 1 + X 0 + X 1)]
        (fun x => ![3 * x 0 - 2, 3 * x 1 - 3 * x 0 + 1])
        (fun x i => by fin_cases i <;> (simp; try ring)) (ih k hk _ fun t ht => ?_)
      have ht01 := mem k hk t ht
      have hcast : (((2 ^ n + k : ℕ) : ℝ)) = 2 ^ n + k := by push_cast; ring
      have h1 := hF ((1 + t) / 2) (by
        rw [hcast, pow_succ, ← div_div, ← div_div, add_div, add_assoc, add_div ((2:ℝ) ^ n), div_self h2n.ne']
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [hc.rightX t ht01, hc.rightY t ht01] at h1
      rw [eval_subst, ← h1]
      congr 2
      ext i; fin_cases i <;> (simp; ring)

/-- **No polynomial vanishes on a piece of an Apollonian curve.**  If `F` vanishes at all points of the curve with
parameters in `[a, b]`, `0 ≤ a < b ≤ 1`, then `F = 0`.  (Affine coordinate changes do not matter, since they map
polynomials to polynomials.) -/
theorem no_polynomial {X' Y' : ℝ → ℝ} (hc : IsCurve X' Y') {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (F : MvPolynomial (Fin 2) ℝ) (hF : ∀ t ∈ Icc a b, eval ![X' t, Y' t] F = 0) : F = 0 := by
  -- a dyadic interval inside `[a, b]`
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (b - a))
  have hba : 0 < b - a := by linarith
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  have hnn : (n:ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hlen : 2 < (b - a) * 2 ^ n := by
    have := (div_lt_iff₀ hba).1 (hn.trans hnn); linarith
  set i := ⌈a * 2 ^ n⌉₊ with hi
  have h1 : a * 2 ^ n ≤ i := Nat.le_ceil _
  have h2 : (i:ℝ) < a * 2 ^ n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (i:ℝ) + 1 < b * 2 ^ n := by nlinarith
  have hi2 : i < 2 ^ n := by
    have : (i:ℝ) < 2 ^ n := by nlinarith
    exact_mod_cast this
  refine no_polynomial_dyadic hc n i hi2 F fun t ht => hF t ⟨?_, ?_⟩
  · exact le_trans ((le_div_iff₀ h2n).2 h1) ht.1
  · exact le_trans ht.2 ((div_le_iff₀ h2n).2 h3.le)

end ApollonianCurve

#print axioms ApollonianCurve.curve_of_G
#print axioms ApollonianCurve.no_polynomial
