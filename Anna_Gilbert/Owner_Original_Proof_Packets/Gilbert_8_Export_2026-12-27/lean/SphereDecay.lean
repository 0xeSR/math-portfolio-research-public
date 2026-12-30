import TriangleMeans

/-! Q6 analytic estimates. Write λ = exp u, n = exp (uL).
A fixed loss ε in the radius beats the polynomial prefactor. -/
namespace Gilbert.SphereDecay
open Gilbert.Fat Finset Real Filter Topology

noncomputable def g (u L : ℝ) (r : ℕ) := ((r:ℝ)+1)^2 * exp (u*r) * (u*L)
noncomputable def P (u L : ℝ) := (3*L)^2 * (u*L)

lemma one (u L : ℝ) (hu : 0 < u) (hl : 2 ≤ L) {r : ℕ} (h : (r:ℝ)+1 ≤ 3*L) :
    g u L r ≤ P u L * exp (u*r) := by
  unfold g P
  rw [mul_right_comm]
  have : 0 < L := by linarith
  gcongr

lemma ball (u L : ℝ) (hu : 0 < u) (hl : 2 ≤ L) {r : ℕ} (h : (r:ℝ)+1 ≤ 3*L) :
    nb (g u L) r ≤ 3*L * (P u L * exp (u*r)) := by
  have l : 0 < L := by linarith
  have p : 0 ≤ P u L := by unfold P; positivity
  unfold nb
  calc
    _ ≤ ∑ _i ∈ range (r+1), P u L * exp (u*r) := by
      apply sum_le_sum
      intro i hi
      have k : (i:ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      apply (one u L hu hl (r:=i) (by linarith)).trans
      gcongr
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right h (by positivity)

lemma convolution (u L : ℝ) (hu : 0 < u) (hl : 2 ≤ L) {D : ℕ} (h : (D:ℝ)+1 ≤ 3*L) :
    √(T (g u L) D) ≤ 3*L * P u L * exp (u*D/2) := by
  have l : 0 < L := by linarith
  have p : 0 ≤ P u L := by unfold P; positivity
  let X := P u L ^ 2 * exp (u*D)
  have x0 : 0 ≤ X := by unfold X; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _k ∈ range (D+1), 3*L*X := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ _j ∈ range (D+1-k), X := by
          apply sum_le_sum
          intro j hj
          have a := mem_range.mp hj
          have b : (k:ℝ)+j ≤ D := by exact_mod_cast (show k+j ≤ D by omega)
          have kn : 0 ≤ (k:ℝ) := by positivity
          have jn : 0 ≤ (j:ℝ) := by positivity
          calc
            _ ≤ P u L * exp (u*k) * (P u L * exp (u*j)) :=
              mul_le_mul (one u L hu hl (by linarith)) (one u L hu hl (by linarith))
                (by unfold g; positivity) (by positivity)
            _ = P u L ^ 2 * exp (u*((k:ℝ)+j)) := by rw [mul_add,exp_add]; ring
            _ ≤ X := by unfold X; gcongr
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          have e : ((D+1-k:ℕ):ℝ) ≤ (D:ℝ)+1 := by exact_mod_cast Nat.sub_le (D+1) k
          exact mul_le_mul_of_nonneg_right (e.trans h) x0
    _ ≤ 3*L*(3*L*X) := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      unfold X
      rw [mul_pow,← Real.exp_nat_mul]
      norm_num
      rw [show 2*(u*(D:ℝ)/2) = u*D by ring]
      ring

noncomputable def err (u ε γ L : ℝ) :=
  (3^7*u^2*exp u/γ) * (L^9 * exp (-(ε*u/2)*L))

lemma decay (u ε γ : ℝ) (hu : 0 < u) (he : 0 < ε) :
    Tendsto (err u ε γ) atTop (𝓝 0) := by
  have t := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((9:ℕ):ℝ) (ε*u/2) (by positivity)
  simpa only [err,Real.rpow_natCast,mul_zero] using t.const_mul (3^7*u^2*exp u/γ)

theorem estimate {u ε γ L N : ℝ} (hu : 0 < u) (he : 0 < ε) (hsmall : ε ≤ 1/4)
    (hg : 0 < γ) (hl : 2 ≤ L) (hn : γ * exp (u*L) ≤ N)
    {D r : ℕ} (hd : (D:ℝ) ≤ (1+ε)*L) (hr : (r:ℝ) ≤ (1/2-ε)*L+1) :
    ((D:ℝ)+1)*nb (g u L) r*√(T (g u L) D)/N ≤ err u ε γ L := by
  have l : 0 < L := by linarith
  have p : 0 ≤ P u L := by unfold P; positivity
  have d : (D:ℝ)+1 ≤ 3*L := by nlinarith
  have b : (r:ℝ)+1 ≤ 3*L := by nlinarith
  have pn : 0 < γ * exp (u*L) := by positivity
  have e : u*r + u*D/2 - u*L ≤ u + -(ε*u/2)*L := by
    linarith [mul_le_mul_of_nonneg_left hr hu.le,mul_le_mul_of_nonneg_left hd hu.le]
  have nn : 0 ≤ nb (g u L) r := by
    apply sum_nonneg; intro i _; unfold g; positivity
  calc
    _ ≤ (3*L)*(3*L * (P u L * exp (u*r)))*(3*L * P u L * exp (u*D/2))/(γ*exp (u*L)) :=
      div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul d (ball u L hu hl b) nn (by positivity))
        (convolution u L hu hl d) (by positivity) (by positivity)) pn hn
    _ = ((3*L)^3 * P u L^2 / γ) * exp (u*r + u*D/2 - u*L) := by
      rw [exp_sub,exp_add]; ring
    _ ≤ ((3*L)^3 * P u L^2 / γ) * exp (u + -(ε*u/2)*L) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by positivity)
    _ = _ := by unfold err P; rw [exp_add]; ring

end Gilbert.SphereDecay
#print axioms Gilbert.SphereDecay.estimate
#print axioms Gilbert.SphereDecay.decay
