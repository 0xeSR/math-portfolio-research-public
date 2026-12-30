import DemandDriver
/-! Quantitative conclusion of the one-deficit reduction.
The external hardness statement is not a premise of the reduction. -/
namespace Gilbert.DemandThreshold
open Gilbert.DemandCost Gilbert.DemandDriver Gilbert.DemandGraph Real Filter
open scoped Topology

lemma dominates (C : ℝ) (q : ℕ) {a : ℝ} (p : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C * (log n)^q < exp (a * √(log n)) := by
  have sq : Tendsto (fun x : ℝ => √x) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop (r^2)] with x h
    exact Real.le_sqrt_of_sq_le h
  have up : Tendsto (fun n : ℕ => a * √(log n)) atTop atTop :=
    (sq.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop p
  have g := (Real.tendsto_exp_div_pow_atTop (2*q)).comp up
  filter_upwards [g.eventually (eventually_gt_atTop (C/a^(2*q))),
    eventually_ge_atTop (2:ℕ)] with n h k
  have l : 0 < log n := Real.log_pos (by exact_mod_cast k)
  change C/a^(2*q) < exp (a * √(log n))/(a * √(log n))^(2*q) at h
  rw [lt_div_iff₀ (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    pow_mul,Real.sq_sqrt l.le] at h
  exact h

lemma cost (b d n : ℕ) :
    duration b d n ≤ (6+b*3^d)*(n+1)^(10+5*d) := by
  have m (i : ℕ) (h : i ≤ 10) : n^i ≤ (n+1)^10 :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) h)
  have k : costBound n ≤ 6*(n+1)^10 := by
    unfold costBound
    have j : n*n*(n*n+1) = n^4+n^2 := by ring
    rw [j,← pow_two]
    have x := m 2 (by decide)
    have y := m 5 (by decide)
    have z := m 4 (by decide)
    have t := m 10 (by decide)
    omega
  have g : n^5+(n+1)+1 ≤ 3*(n+1)^5 := by
    have x : n^5 ≤ (n+1)^5 := Nat.pow_le_pow_left (Nat.le_succ n) 5
    have y : n+1 ≤ (n+1)^5 := Nat.le_self_pow (by decide) _
    omega
  rw [add_mul]
  refine Nat.add_le_add (k.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.pow_le_pow_left g _).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem quantitative {io : Bool} {ask : Oracle} {C : ℝ} {q b d : ℕ} (hc : 0 ≤ C)
    (ok : Specification ask io C q b d) {a : ℝ} (p : 0 < a) :
    ∃ n₀, ∀ (D : Data) [DecidableRel D.base.Adj], n₀ ≤ D.n →
      Function.Injective (fun i => (D.s i,D.t i)) →
      Multicut D (run D ask).1 ∧
      (∀ F, Multicut D F → ((run D ask).1.card:ℝ) ≤ exp (a * √(log D.n))*F.card) ∧
      (run D ask).2 ≤ (6+b*3^d)*(D.n+1)^(10+5*d) := by
  obtain ⟨n,h⟩ := eventually_atTop.1 (dominates (C*5^q) q p)
  refine ⟨max 2 n,?_⟩
  intro D _ hn u
  obtain ⟨j,k⟩ := max_le_iff.mp hn
  obtain ⟨f,r,t⟩ := DemandDriver.transfer D j u hc ok
  exact ⟨f,fun F w => (r F w).trans (mul_le_mul_of_nonneg_right (h _ k).le (by positivity)),
    t.trans (cost b d D.n)⟩

end Gilbert.DemandThreshold
#print axioms Gilbert.DemandThreshold.quantitative
