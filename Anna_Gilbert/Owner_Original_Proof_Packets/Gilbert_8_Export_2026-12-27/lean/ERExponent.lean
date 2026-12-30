import ERLaw
/-! A uniform exponent of at least 2 for the layer thresholds. -/
namespace Gilbert.ERExponent
open Real

lemma log_bound {x : ℝ} (a : 1 ≤ x) : 2*(x-1) ≤ (x+1)*log x := by
  let f (y : ℝ) := (y+1)*log y-2*(y-1)
  have D (y : ℝ) (p : 0 < y) : HasDerivAt f (log y + y⁻¹-1) y := by
    have u := ((hasDerivAt_id' y).add_const (1:ℝ)).mul (Real.hasDerivAt_log p.ne')
    have v := ((hasDerivAt_id' y).sub_const (1:ℝ)).const_mul (2:ℝ)
    convert u.sub v using 1
    field_simp
    ring
  have m : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun y => log y+y⁻¹-1) (convex_Ici _)
    · exact fun y h => (D y (zero_lt_one.trans_le h)).continuousAt.continuousWithinAt
    · exact fun y h => (D y (zero_lt_one.trans_le (interior_subset h))).hasDerivWithinAt
    · intro y h
      have p : 0 < y := zero_lt_one.trans_le (interior_subset h)
      have z := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
      rw [Real.log_inv] at z
      linarith
  have h := m (Set.left_mem_Ici (a:=1)) a a
  simpa [f,sub_nonneg] using h

noncomputable def s (z : ℝ) := log (((z+1)/z)^2)

lemma exponent (z : ℝ) (h : 0 < z) :
    0 ≤ s z ∧ 2 ≤ (z+1)^2*s z - z^2*(exp (s z)-1) := by
  have a : 1 ≤ (z+1)/z := (one_le_div h).mpr (by linarith)
  have l := log_bound a
  have k : 2 ≤ (2*z+1)*log ((z+1)/z) := by
    have e : ((z+1)/z+1)*log ((z+1)/z)*z = (2*z+1)*log ((z+1)/z) := by
      field_simp; ring
    have u := mul_le_mul_of_nonneg_right l h.le
    rw [e,show 2*((z+1)/z-1)*z=2 by field_simp; ring] at u
    exact u
  unfold s
  constructor
  · exact Real.log_nonneg (one_le_pow₀ a)
  rw [Real.exp_log (by positivity),Real.log_pow,Nat.cast_ofNat]
  have eq : z^2*(((z+1)/z)^2-1)=2*z+1 := by field_simp; ring
  rw [eq]
  have m := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*(z+1)^2 by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*z+1 by positivity)).mp
  linarith only [m]

noncomputable def cap (lam : ℝ) (n r : ℕ) := ((r:ℝ)+1)^2*lam^r*log n

lemma concentration {lam : ℝ} {n r : ℕ} (a : 1 < lam) (m : 1 ≤ n)
    {i k : ℕ} (big : cap lam n (r+1) ≤ k)
    (small : (i:ℝ) ≤ cap lam n r*n) (p : ERLaw.prob lam n = lam/n) :
    2*lam*log n ≤ (k:ℝ)*s (r+1) - (i:ℝ)*(ERLaw.prob lam n*(exp (s (r+1))-1)) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast m
  have l := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast m)
  have lp : 0 < lam := by linarith
  let z := (r:ℝ)+1
  obtain ⟨sp,ep⟩ := exponent z (by unfold z; positivity)
  have t := mul_le_mul_of_nonneg_right big sp
  have v := mul_le_mul_of_nonneg_right small
    (mul_nonneg (div_nonneg lp.le n0.le) (sub_nonneg.mpr (Real.one_le_exp sp)))
  rw [mul_assoc (cap _ _ _) (n:ℝ),← mul_assoc (n:ℝ),mul_div_cancel₀ _ n0.ne'] at v
  have e := mul_le_mul_of_nonneg_right ep (show 0 ≤ lam^(r+1)*log n by positivity)
  have g := mul_le_mul_of_nonneg_right
    (show lam ≤ lam^(r+1) by rw [pow_succ]; exact le_mul_of_one_le_left lp.le (one_le_pow₀ a.le)) l
  unfold cap at t v
  rw [Nat.cast_add,Nat.cast_one] at t
  rw [pow_succ lam r] at e t g
  rw [p]
  unfold z at *
  linarith only [t,v,e,g]

end Gilbert.ERExponent
#print axioms Gilbert.ERExponent.concentration
