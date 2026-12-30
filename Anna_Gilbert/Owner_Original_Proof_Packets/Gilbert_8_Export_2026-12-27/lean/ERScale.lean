import ERLarge
/-! Growth parameters, with separate choices for all roots and for
almost all roots. -/
namespace Gilbert.ERScale
open Gilbert.ERExpansion Filter Real
open scoped Topology

structure Stage (lam : ℝ) where
  θ : ℝ
  rate : Rate lam θ
  a : ℝ
  t : ℝ
  z : ℝ
  low : 1/2 < a
  high : a < 1
  tp : 0 < t
  zp : 0 < z
  gap : a < (z-t)*log θ

variable {lam : ℝ}

lemma typical (h : 1 < lam) (z : ℝ) (p : 0 < z) (k : 1/2 < z*log lam) :
    ∃ S : Stage lam, S.z = z := by
  let v := min 1 (z*log lam)
  let a := (1/2+v)/2
  have hv : 1/2 < v := lt_min (by norm_num) k
  have al : 1/2 < a := by unfold a; linarith
  have ah : a < v := by unfold a; linarith
  have x := ah.trans_le (min_le_right _ _)
  let u := (a/z+log lam)/2
  have g : a/z < log lam := (div_lt_iff₀ p).mpr (by linarith)
  have l : a/z < u := by unfold u; linarith
  have y : 0 < u := lt_trans (div_pos (by linarith) p) l
  have above : 1 < exp u := one_lt_exp_iff.mpr y
  have below : exp u < lam := (exp_lt_exp.mpr
    (show u < log lam by unfold u; linarith)).trans_eq (exp_log (by linarith))
  obtain ⟨R⟩ := rate above below
  let t := (z-a/u)/2
  have j : a/u < z := (div_lt_iff₀ y).mpr (by linarith [(div_lt_iff₀ p).mp l])
  have m : 0 < t := by unfold t; linarith
  refine ⟨⟨_,R,a,t,z,al,ah.trans_le (min_le_left _ _),m,p,?_⟩,rfl⟩
  rw [log_exp,← div_lt_iff₀ y]
  unfold t; linarith

lemma uniform (h : 1 < lam) :
    ∃ S : Stage lam, 2 ≤ S.rate.c*S.t := by
  obtain ⟨R⟩ := rate (θ:=(1+lam)/2) (lam:=lam) (by linarith) (by linarith)
  have g := log_pos R.gt
  let t := 2/R.c
  let z := t+1/log ((1+lam)/2)
  have p := R.cp
  have u : 0 < t := by unfold t; positivity
  refine ⟨⟨_,R,3/4,t,z,by norm_num,by norm_num,u,by unfold z; positivity,?_⟩,?_⟩
  · unfold z; rw [add_sub_cancel_left,div_mul_cancel₀ _ g.ne']; norm_num
  · change 2 ≤ R.c*(2/R.c)
    rw [mul_div_cancel₀ _ p.ne']

noncomputable def steps (S : Stage lam) (n : ℕ) := ⌊S.z*log n⌋₊
noncomputable def warm (S : Stage lam) (n : ℕ) := ⌈S.t*log n⌉₊
noncomputable def goal (S : Stage lam) (n : ℕ) := exp (S.a*log n)

structure Ready (S : Stage lam) (γ : ℝ) (n : ℕ) : Prop where
  npos : 0 < (n:ℝ)
  log1 : 1 ≤ log n
  steps_lt : steps S n < n
  enough : (warm S n:ℝ) ≤ γ*n
  prior : warm S n ≤ steps S n
  count : 1 ≤ warm S n
  past : goal S n ≤ S.θ^(steps S n - warm S n)
  small : goal S n ≤ S.rate.α * n
  connect : (12*(n:ℝ)*log n)*((steps S n:ℝ)+1)^2 ≤ (goal S n)^2

lemma decay (b : ℝ) (h : 0 < b) (r : ℕ) :
    Tendsto (fun n : ℕ => (log n)^r*exp (-(b*log n))) atTop (𝓝 0) := by
  have k := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) b h
  simpa only [Function.comp_def,Real.rpow_natCast,neg_mul] using
    k.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma dominate (b : ℝ) (h : 0 < b) (r : ℕ) (K : ℝ) {y : ℝ} (p : 0 < y) :
    ∀ᶠ n : ℕ in atTop, K*(log n)^r < y * exp (b*log n) := by
  have k := (decay b h r).const_mul K
  rw [mul_zero] at k
  filter_upwards [k.eventually (gt_mem_nhds p)] with n u
  change K*((log n)^r*exp (-(b*log n))) < y at u
  rwa [exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at u

end Gilbert.ERScale
#print axioms Gilbert.ERScale.typical
#print axioms Gilbert.ERScale.dominate
