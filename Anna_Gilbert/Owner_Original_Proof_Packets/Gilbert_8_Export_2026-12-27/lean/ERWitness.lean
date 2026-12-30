import ERCouple
/-! A bad exposure has a short positive witness preserved by thinning
and a large set of forced absences recognizable in the thinned sample. -/
namespace Gilbert.ERWitness
open Gilbert.ERLaw Gilbert.ERTilt Gilbert.ERCouple Finset Real
open scoped Classical

variable {n : ℕ}
abbrev Outcome (n : ℕ) := SampleSpace n

structure Witness (F : Outcome n → Prop) (m : Outcome n → ℕ)
    (S : Outcome n → Finset (Pair n)) : Prop where
  zero : ∀ b, F b → ∀ i ∈ S b, b i = false
  keep : ∀ b, F b → ∃ T : Finset (Pair n), T.card ≤ m b ∧ (∀ i∈T, b i = true) ∧
    ∀ c, Below c b → (∀ i∈T, c i = true) → F c ∧ S c = S b ∧ m c = m b

variable {F : Outcome n → Prop} {m : Outcome n → ℕ} {S : Outcome n → Finset (Pair n)}
    {p q : ℝ}

noncomputable def flow (F : Outcome n → Prop) (m : Outcome n → ℕ) (S : Outcome n → Finset (Pair n))
    (p q : ℝ) (b c : Outcome n) :=
  if F c then
    ((if ∀ i ∈ S c, b i = false then mass p q b c else 0) * (p/q)^(m c)) else 0

lemma row (h : Witness F m S) (a : 0 < q) (k : q < p) (l : p ≤ 1)
    (b : Outcome n) (e : F b) :
    (∏ i, factor p (b i)) ≤ ∑ c, flow F m S p q b c := by
  obtain ⟨T,r,g,j⟩ := h.keep b e
  have t := retain (a.trans k) q b T g
  calc
    _ = (∑ c, if ∀ i∈T, c i = true then mass p q b c else 0)*(p/q)^T.card := by
      rw [t,mul_assoc,← mul_pow,div_mul_div_cancel₀ (a.trans k).ne',div_self a.ne',one_pow,mul_one]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro c _
      have positive : 0 < p := a.trans k
      have z := ERCouple.nn a k l b c
      have v : 0 ≤ flow F m S p q b c := by unfold flow; split_ifs <;> positivity
      split
      · rename_i u
        by_cases y : mass p q b c = 0
        · simpa [y] using v
        obtain ⟨e',t',r'⟩ := j c (nested y) u
        rw [flow,if_pos e',t',r',if_pos (h.zero b e)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div a).mpr k.le) r) z
      · simpa using v

lemma col (a : 0 < q) (k : q < p) (l : p ≤ 1) (t : ℝ)
    (bound : ∀ c, F c → (m c:ℝ)*log (p/q) - (S c).card*(p-q) ≤ t) (c : Outcome n) :
    (∑ b, flow F m S p q b c) ≤ (∏ i, factor q (c i)) * exp t := by
  have qp := a.trans k
  have nn : 0 ≤ ∏ i, factor q (c i) := prod_nonneg fun _ _ => by
    unfold factor; split <;> linarith
  by_cases g : F c
  · simp only [flow,if_pos g,← sum_mul]
    refine (mul_le_mul_of_nonneg_right (absent a k l c (S c)) (by positivity :
      0 ≤ (p/q)^(m c))).trans ?_
    rw [mul_assoc,← Real.exp_log (show 0 < p/q by positivity),← Real.exp_nat_mul,
      ← exp_add,Real.log_div qp.ne' a.ne']
    apply mul_le_mul_of_nonneg_left _ nn
    apply exp_le_exp.mpr
    have z := bound c g
    rw [Real.log_div qp.ne' a.ne'] at z
    linarith
  · simp only [flow,if_neg g,sum_const_zero]; positivity

theorem comparison {lam : ℝ} (h : Witness F m S) (a : 0 < q)
    (k : q < prob lam n) (t : ℝ)
    (bound : ∀ c, F c → (m c:ℝ)*log (prob lam n/q) - (S c).card*(prob lam n-q) ≤ t) :
    risk lam F ≤ exp t := by
  have l : prob lam n ≤ 1 := min_le_left _ _
  let A := flow F m S (prob lam n) q
  calc
    _ ≤ ∑ b, ∑ c, A b c := by
      unfold risk
      rw [sum_filter]
      apply sum_le_sum
      intro b _
      split
      · exact row h a k l b (by assumption)
      · apply sum_nonneg
        intro c _
        have z := ERCouple.nn a k l b c
        have hp := a.trans k
        unfold A flow; split_ifs <;> positivity
    _ ≤ ∑ c : Outcome n, (∏ i, factor q (c i))*exp t := by
      rw [sum_comm]
      exact sum_le_sum fun c _ => col a k l t bound c
    _ = _ := by rw [← sum_mul,marginal,one_mul]

end Gilbert.ERWitness
#print axioms Gilbert.ERWitness.comparison
