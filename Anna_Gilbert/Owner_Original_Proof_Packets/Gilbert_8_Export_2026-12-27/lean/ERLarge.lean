import ERExpansion
import ERClosure
import ERGrowth
/-! A linear largest component without assuming a survival law.
Seed prefixes cross a macroscopic threshold in one step. If each
component is small the first crossing yields a forbidden closed set. -/
namespace Gilbert.ERLarge
open Gilbert.ERLaw Gilbert.ERForest Gilbert.ERExpansion Gilbert.ERClosure
open Gilbert.ERGrowth Gilbert.ERCounts Gilbert.GiantLimit Filter Real
open scoped Topology Classical

variable {lam θ : ℝ} {n : ℕ} (R : Rate lam θ)

lemma finite (h : lam ≤ n) (p : 0 < (n:ℝ)) {γ : ℝ}
    (a : 0 < γ) (u : γ ≤ 1) (z : 2*γ ≤ R.α) :
    (∑ b : SampleSpace n, if ¬ (γ*n ≤ (giant b).N) then weight lam b else 0) ≤
      n * exp (-(R.c*(γ*n))) := by
  let E (i : Fin n) := slow R (initial n (i.val+1)) n (γ*n)
  have step (b : SampleSpace n) (no : ∀ i, ¬ E i b) : γ*n ≤ (giant b).N := by
    by_contra! m
    obtain ⟨i,l,r⟩ := intermediate b (mul_pos a p) (by simpa using mul_le_mul_of_nonneg_right u p.le)
    apply no i
    unfold E slow
    rw [stable]
    have t := mul_le_mul_of_nonneg_right z p.le
    exact ⟨l,by linarith,le_mul_of_one_le_left (by positivity) R.gt.le⟩
  simpa using union_bound lam E (fun b => γ*n ≤ (giant b).N) step
    (fun i => failure R _ _ _ h)

lemma vanish (a : ℝ) (h : 0 < a) :
    Tendsto (fun n : ℕ => (n:ℝ)*exp (-(a*n))) atTop (𝓝 0) := by
  have x := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) a h
  simpa only [Function.comp_def,Real.rpow_one,neg_mul] using x.comp tendsto_natCast_atTop_atTop

theorem linear (a : 1 < lam) :
    ∃ γ : ℝ, 0 < γ ∧ Whp (law lam) (fun n s => γ*n ≤ (s.N:ℝ)) := by
  obtain ⟨Q⟩ := rate (θ:=(1+lam)/2) (lam:=lam) (by linarith) (by linarith)
  let γ := min 1 (Q.α/2)
  have p : 0 < γ := lt_min zero_lt_one (half_pos Q.ap)
  have u : γ ≤ 1 := min_le_left _ _
  have z : 2*γ ≤ Q.α := by linarith [show γ ≤ Q.α/2 from min_le_right _ _]
  refine ⟨γ,p,ERCounts.push (E:=fun n b => γ*n ≤ (giant b).N) ?_ (fun _ _ _ e => e)⟩
  intro ξ hx
  have k := vanish (Q.c*γ) (mul_pos Q.cp p)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop lam),
    k.eventually (gt_mem_nhds hx)] with n m v
  have t := finite Q m ((zero_lt_one.trans a).trans_le m) p u z
  rw [← mul_assoc] at t
  exact t.trans_lt v

end Gilbert.ERLarge
#print axioms Gilbert.ERLarge.linear
