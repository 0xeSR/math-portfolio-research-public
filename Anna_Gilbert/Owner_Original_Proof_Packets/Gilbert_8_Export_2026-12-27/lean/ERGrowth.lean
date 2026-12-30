import ERTrials
import ERExponent
import ERFinal
/-! Simultaneous sphere bounds. Failures at a fixed vertex are charged
to a first crossing, and the resulting union bound is uniform over
all vertices and all radii. -/
namespace Gilbert.ERGrowth
open Gilbert.ERLaw Gilbert.ERBits Gilbert.ERFrontier Gilbert.ERExponent
open Gilbert.ERTilt Gilbert.ERCounts Finset Real Filter
open scoped Classical Topology

variable {n : ℕ}
def crossing (lam : ℝ) (w : Fin n) (r : ℕ) (b : SampleSpace n) :=
  ((layer b w r).card:ℝ) ≤ cap lam n r ∧ cap lam n (r+1) < ((layer b w (r+1)).card:ℝ)

lemma first (lam : ℝ) (a : 1 < lam) (m : lam ≤ n) (w : Fin n) (r : ℕ) :
    risk lam (crossing lam w r) ≤ exp (-(2*lam*log n)) := by
  have h : 0 < lam := zero_lt_one.trans a
  have k : 1 ≤ n := by exact_mod_cast (a.le.trans m)
  apply ERTilt.tail lam (s ((r:ℝ)+1)) _ _ (free w r (cap lam n r))
  intro b u
  obtain ⟨x,y⟩ := u
  rw [eligible,if_pos x]
  apply ERExponent.concentration a k _ _ (exact_parameter h m)
  · exact y.le.trans (by exact_mod_cast ERTrials.enough b w r)
  · exact (show ((boundary b w r).card:ℝ) ≤ ((layer b w r).card:ℝ)*n by
      exact_mod_cast ERTrials.size b w r).trans (mul_le_mul_of_nonneg_right x (by positivity))

def growth (lam : ℝ) (n : ℕ) (b : SampleSpace n) :=
  ∀ w r, ((univ.filter fun v => (graph b).Reachable w v ∧
    (graph b).dist w v = r).card:ℝ) ≤ cap lam n r

lemma reaches (lam : ℝ) (a : 1 < lam) (m : 1 ≤ log n) (b : SampleSpace n)
    (h : ∀ w (i : Fin n), ¬ crossing lam w i b) : growth lam n b := by
  intro w r
  rw [← layer_eq]
  induction r with
  | zero => simpa [cap,base] using m
  | succ i ih =>
    by_cases z : i < n
    · exact le_of_not_gt fun e => h w ⟨i,z⟩ ⟨ih,e⟩
    have d : ((layer b w (i+1)).card:ℝ) ≤ n := by
      exact_mod_cast (card_le_univ (layer b w (i+1))).trans_eq (Fintype.card_fin n)
    have v : (n:ℝ) ≤ i := by exact_mod_cast le_of_not_gt z
    have l : (n:ℝ) ≤ ((↑(i+1:ℕ):ℝ)+1)^2 := by push_cast; nlinarith
    unfold cap
    exact (d.trans l).trans ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ a.le)).trans
      (le_mul_of_one_le_right (by have := a.le; positivity) m))

lemma union_bound {I : Type} [Fintype I] (lam : ℝ) (p : I → SampleSpace n → Prop)
    (g : SampleSpace n → Prop) (h : ∀ b, (∀ i, ¬ p i b) → g b)
    {t : ℝ} (u : ∀ i, risk lam (p i) ≤ t) :
    (∑ b, if ¬ g b then weight lam b else 0) ≤ (Fintype.card I:ℝ)*t := by
  calc
    _ ≤ ∑ b, ∑ i, if p i b then weight lam b else 0 := by
      apply sum_le_sum
      intro b _
      split
      · rename_i a
        have e : ∃ i, p i b := by by_contra! x; exact a (h b x)
        obtain ⟨i,m⟩ := e
        simpa only [if_pos m] using single_le_sum
          (f:=fun j => if p j b then weight lam b else 0)
          (fun _ _ => by dsimp only; split; exact ERLaw.nn lam b; exact le_rfl) (mem_univ i)
      · exact sum_nonneg (fun _ _ => by split; exact ERLaw.nn lam b; exact le_rfl)
    _ ≤ ∑ _ : I, t := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]; exact u i
    _ = _ := by simp

theorem finite (lam : ℝ) (a : 1 < lam) (m : lam ≤ n) (l : 1 ≤ log n) :
    (∑ b, if ¬ growth lam n b then weight lam b else 0) ≤ exp (-((2*lam-2)*log n)) := by
  have k := union_bound lam (fun i : Fin n × Fin n => crossing lam i.1 i.2)
    (growth lam n) (fun b r => reaches lam a l b (fun w i => r (w,i))) (fun i => first lam a m i.1 i.2)
  have nz : 0 < (n:ℝ) := (zero_lt_one.trans a).trans_le m
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at k
  rw [show -((2*lam-2)*log n) = log n + log n + -(2*lam*log n) by ring,
    exp_add,exp_add,exp_log nz]
  exact k

theorem whp (lam : ℝ) (a : 1 < lam) : Raw lam (growth lam) := by
  intro ξ h
  have l := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have p := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (l.const_mul_atTop (show 0 < 2*lam-2 by linarith)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop lam),
    l.eventually (eventually_ge_atTop 1),p.eventually (gt_mem_nhds h)] with n m big low
  exact (finite lam a m big).trans_lt low

end Gilbert.ERGrowth
#print axioms Gilbert.ERGrowth.whp
