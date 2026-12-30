import ERScale
/-! A ball has enough time to grow past n^a. At the same time
n^a is small compared with the volume cap in the lower-tail lemma. -/
namespace Gilbert.ERReady
open Gilbert.ERScale Real Filter
variable {lam : ℝ}

theorem eventual (S : Stage lam) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ n in atTop, Ready S γ n := by
  have b := S.high
  have c := S.low
  have u := log_pos S.rate.gt
  have h := S.gap
  have v := S.zp
  have p := S.tp
  let d := (S.z-S.t)*log S.θ-S.a
  have dp : 0 < d := sub_pos.mpr h
  have grow := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop dp
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop (2*log S.θ)),
    dominate 1 (by norm_num) 1 S.z zero_lt_one,
    dominate 1 (by norm_num) 1 (S.t+1) hg,
    dominate (1-S.a) (by linarith) 0 1 S.rate.ap,
    dominate (2*S.a-1) (by linarith) 3 (12*(S.z+1)^2) zero_lt_one]
      with n n1 l m g k a r
  have np : 0 < (n:ℝ) := by exact_mod_cast n1
  change 1 ≤ log n at l
  have ln : 0 < log n := by linarith
  change 2*log S.θ ≤ d*log n at m
  unfold d at m
  simp only [one_mul,pow_one,exp_log np] at g k
  have fl : (steps S n:ℝ) ≤ S.z*log n := Nat.floor_le (by positivity)
  have f : S.z*log n < (steps S n:ℝ)+1 := Nat.lt_floor_add_one _
  have ce : S.t*log n ≤ (warm S n:ℝ) := Nat.le_ceil _
  have j : (warm S n:ℝ) < S.t*log n+1 := Nat.ceil_lt_add_one (by positivity)
  have q : S.a*log n ≤ ((steps S n:ℝ)-(warm S n:ℝ))*log S.θ := by
    linarith only [m,mul_lt_mul_of_pos_right f u,mul_lt_mul_of_pos_right j u]
  have t : warm S n ≤ steps S n := by
    have a0 : 0 < S.a := by linarith
    have y := (mul_pos a0 ln).trans_le q
    have x : (warm S n:ℝ) < steps S n := by
      by_contra! z
      exact y.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) u.le)
    exact_mod_cast x.le
  refine ⟨np,l,by exact_mod_cast fl.trans_lt g,by linarith, t,?_,?_,?_,?_⟩
  · have z := (mul_pos p ln).trans_le ce
    exact_mod_cast (show 0 < (warm S n:ℝ) from z)
  · have z := exp_le_exp.mpr q
    rw [← Nat.cast_sub t,exp_nat_mul,exp_log (zero_lt_one.trans S.rate.gt)] at z
    exact z
  · simp only [pow_zero,mul_one] at a
    have x := mul_le_mul_of_nonneg_right a.le (exp_pos (S.a*log n)).le
    rw [one_mul,mul_assoc,← exp_add,show (1-S.a)*log n+S.a*log n=log n by ring,
      exp_log np] at x
    exact x
  · have y : (steps S n:ℝ)+1 ≤ (S.z+1)*log n := by linarith
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y 2)
      (show 0 ≤ 12*(n:ℝ)*log n by positivity)
    apply le_trans e
    rw [one_mul] at r
    unfold goal
    rw [sq (exp _),← exp_add]
    have z := mul_le_mul_of_nonneg_left r.le np.le
    rw [show S.a*log n+S.a*log n=log n+(2*S.a-1)*log n by ring,exp_add,exp_log np]
    convert z using 1; ring

end Gilbert.ERReady
#print axioms Gilbert.ERReady.eventual
