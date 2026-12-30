import ERTravel
import ERReady
/-! A negligible fraction of roots are slow at the sharp scale.
At the more generous scale no slow root remains with high probability. -/
namespace Gilbert.ERSlowRoots
open Gilbert.ERScale Gilbert.ERExpansion Gilbert.ERLaw Gilbert.ERTravel
open Gilbert.ERCounts Gilbert.ERGrowth Gilbert.ERReady Gilbert.ERTilt Real Finset Filter
open scoped Classical Topology
variable {lam : ℝ} {n : ℕ} (S : Stage lam)

noncomputable def bad (b : SampleSpace n) := univ.filter fun i => ¬ good S b i

lemma per (v : Fin n) (h : lam ≤ n) :
    (∑ b : SampleSpace n, if ¬ good S b v then weight lam b else 0) ≤
      (steps S n:ℝ) * exp (-(S.rate.c*S.t*log n)) := by
  have e := union_bound lam (fun i : Fin (steps S n) => slow S.rate {v} i (S.t*log n))
    (fun b => good S b v) (fun _ g r k => g ⟨r,k⟩)
    (fun i => failure S.rate _ _ _ h)
  simpa only [Fintype.card_fin,mul_assoc] using e

lemma average (h : lam ≤ n) :
    (∑ b : SampleSpace n, weight lam b * (bad S b).card) ≤
      n*((steps S n:ℝ)*exp (-(S.rate.c*S.t*log n))) := by
  have z (b : SampleSpace n) : weight lam b * (bad S b).card =
      ∑ i, if ¬ good S b i then weight lam b else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  simp_rw [z]
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => per S i h)).trans ?_
  simp

lemma mark (P : SampleSpace n → Prop) (x : ℝ) (hx : 0 < x)
    (u : ∀ b, ¬P b → x ≤ (bad S b).card)
    (h : lam ≤ n) {ξ : ℝ} (k : n*((steps S n:ℝ)*exp (-(S.rate.c*S.t*log n))) < ξ*x) :
    (∑ b, if ¬ P b then weight lam b else 0) < ξ := by
  apply (mul_lt_mul_iff_left₀ hx).mp
  rw [sum_mul]
  refine lt_of_le_of_lt ?_ ((average S h).trans_lt k)
  apply sum_le_sum
  intro b _
  split
  · exact mul_le_mul_of_nonneg_left (u b (by assumption)) (ERLaw.nn lam b)
  · rw [zero_mul]; exact mul_nonneg (ERLaw.nn _ _) (by positivity)

theorem few {δ : ℝ} (a : 0 < δ) : Raw lam (fun n b => ((bad S b).card:ℝ) ≤ δ*n) := by
  intro ξ h
  have p := mul_pos S.rate.cp S.tp
  have m := dominate _ p 1 S.z (mul_pos h a)
  filter_upwards [m,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop lam)] with n l k
  have lp := zero_lt_one.trans ((S.rate.gt.trans S.rate.above).trans S.rate.below)
  have nz := lp.trans_le k
  have nn := log_nonneg (((S.rate.gt.trans S.rate.above).trans S.rate.below).le.trans k)
  have u : (steps S n:ℝ) ≤ S.z*log n := Nat.floor_le (mul_nonneg S.zp.le nn)
  rw [pow_one] at l
  have g := (div_lt_iff₀ (exp_pos _)).mpr (u.trans_lt l)
  apply mark S _ _ (mul_pos a nz) (fun _ e => le_of_not_ge e) k
  rw [exp_neg,← div_eq_mul_inv]
  exact (mul_lt_mul_of_pos_left g nz).trans_eq (by ring)

theorem all (p : 2 ≤ S.rate.c*S.t) : Raw lam (fun _ b => ∀ v, good S b v) := by
  intro ξ h
  have m := dominate 1 (by norm_num) 1 S.z h
  filter_upwards [m,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop lam)] with n l k
  have lp := (S.rate.gt.trans S.rate.above).trans S.rate.below
  have nz := (zero_lt_one.trans lp).trans_le k
  have nn := log_nonneg (lp.le.trans k)
  have u : (steps S n:ℝ) ≤ S.z*log n := Nat.floor_le (mul_nonneg S.zp.le nn)
  rw [pow_one] at l
  have v : (steps S n:ℝ) * exp (-(1*log n)) < ξ := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_lt_iff₀ (exp_pos _)).mpr (u.trans_lt l)
  apply mark S _ 1 one_pos _ k
  · rw [mul_one]
    have x : (n:ℝ)*exp (-(S.rate.c*S.t*log n)) ≤ exp (-(1*log n)) := by
      conv_lhs => lhs; rw [← exp_log nz]
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right p nn])
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left x (Nat.cast_nonneg _)).trans_lt v
  · intro b e
    push_neg at e
    obtain ⟨i,z⟩ := e
    exact_mod_cast (show 1 ≤ (bad S b).card from card_pos.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩)

end Gilbert.ERSlowRoots
#print axioms Gilbert.ERSlowRoots.few
#print axioms Gilbert.ERSlowRoots.all
