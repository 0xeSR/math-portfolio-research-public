import ERLaw
/-! Q6. Separate the probabilistic inputs. The distance input is the
expected fraction of far pairs with both vertices in the giant, using
the entire ambient population as denominator. -/
namespace Gilbert.ERTransfer
open Gilbert.GiantLimit Gilbert.ERLaw Gilbert.SphereDecay Filter Finset Real Topology
open scoped Classical

lemma together {μ : Law} {P Q : ℕ → Sample → Prop} (a : Whp μ P) (b : Whp μ Q) :
    Whp μ (fun n s => P n s ∧ Q n s) := by
  intro ξ h
  filter_upwards [a (ξ/2) (by positivity),b (ξ/2) (by positivity)] with n p q
  let A := (μ.support n).filter fun s => ¬ P n s
  let B := (μ.support n).filter fun s => ¬ Q n s
  have d : ∑ s ∈ A ∪ B, μ.mass n s + ∑ s ∈ A ∩ B, μ.mass n s =
      ∑ s ∈ A, μ.mass n s + ∑ s ∈ B, μ.mass n s := sum_union_inter
  have z := sum_nonneg (s:=A ∩ B) (fun s _ => μ.nn n s)
  refine lt_of_eq_of_lt (b := ∑ s ∈ A ∪ B, μ.mass n s) ?_ ?_
  · apply sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [A,B,mem_union,mem_filter]; tauto
  change ∑ s ∈ A, μ.mass n s < ξ/2 at p
  change ∑ s ∈ B, μ.mass n s < ξ/2 at q
  linarith

noncomputable def expected (μ : Law) (X : ℕ → Sample → ℝ) (n : ℕ) :=
  ∑ s ∈ μ.support n, μ.mass n s * X n s

lemma markov (μ : Law) (X : ℕ → Sample → ℝ) (nn : ∀ n s, 0 ≤ X n s)
    (vanish : Tendsto (expected μ X) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Whp μ (fun n s => X n s ≤ t) := by
  intro ξ h
  filter_upwards [vanish.eventually (gt_mem_nhds (mul_pos h ht))] with n low
  rw [← mul_lt_mul_iff_left₀ ht,sum_mul]
  apply lt_of_le_of_lt _ low
  unfold expected
  refine le_trans (sum_le_sum (g:=fun s => μ.mass n s * X n s) ?_) ?_
  · intro s hs
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp hs).2) (μ.nn _ _)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun s _ _ => mul_nonneg (μ.nn _ _) (nn _ _))

noncomputable def radius (u ε : ℝ) (n : ℕ) := ⌊(1+ε)*scale u n⌋₊
noncomputable def far (u ε : ℝ) (n : ℕ) (s : Sample) :=
  ((univ.filter fun e : Fin s.N × Fin s.N =>
    radius u ε n < s.G.dist e.1 e.2).card : ℝ)

noncomputable def fraction (u ε : ℝ) (n : ℕ) (s : Sample) := far u ε n s / (n:ℝ)^2

theorem reduction (lam γ C : ℝ) (hl : 1 < lam) (hg : 0 < γ) (hc : 2 ≤ C)
    (size : Whp (law lam) (fun n s => γ*n ≤ (s.N:ℝ)))
    (growth : Whp (law lam) (fun n s => ∀ w r,
      ((univ.filter fun v => s.G.dist w v = r).card:ℝ) ≤
      ((r:ℝ)+1)^2 * lam^r * log n))
    (diam : Whp (law lam) (fun n s => ∀ x y,
      (s.G.dist x y:ℝ) ≤ C * scale (log lam) n))
    (typical : ∀ ε : ℝ, 0 < ε →
      Tendsto (expected (law lam) (fraction (log lam) ε)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → Whp (law lam) (fun n => Conclusion (scale (log lam) n) η) := by
  let u := log lam
  have hu : 0 < u := Real.log_pos hl
  apply limit _ hu hg (show 0 < C by linarith)
  intro ε he tiny
  have dist := markov _ _ (fun n s => by unfold fraction far; positivity)
    (typical ε he) (show 0 < ε * γ^2 by positivity)
  apply whp_mono (together size (together growth (together diam dist)))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rintro s ⟨big,grow,diameter,pairs⟩
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have m0 : 0 < (s.N:ℝ) := (mul_pos hg n0).trans_le big
  have l0 : 0 ≤ scale u n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hu.le
  have id : u * scale u n = log n := mul_div_cancel₀ _ hu.ne'
  have d : (radius u ε n : ℝ) ≤ (1+ε)*scale u n :=
    Nat.floor_le (by positivity)
  refine ⟨by rw [id,Real.exp_log n0]; exact big,?_,radius u ε n,⌊C * scale u n⌋₊,
    far u ε n s / (s.N:ℝ)^2,?_,d,?_,Nat.floor_le (mul_nonneg (by linarith) l0),
    ?_,?_⟩
  · intro w r
    unfold g
    rw [id,mul_comm u (r:ℝ),Real.exp_nat_mul,Real.exp_log (show 0 < lam by linarith)]
    exact grow w r
  · apply (div_le_iff₀ (by positivity)).mpr
    unfold fraction at pairs
    calc
      _ ≤ ε * γ^2 * (n:ℝ)^2 := (div_le_iff₀ (by positivity)).mp pairs
      _ = ε * (γ*n)^2 := by ring
      _ ≤ _ := by gcongr
  · apply Nat.le_floor
    exact d.trans (mul_le_mul_of_nonneg_right (by linarith) l0)
  · exact fun x y => Nat.le_floor (diameter x y)
  · rw [Fintype.card_fin,div_mul_cancel₀ _ (by positivity)]
    rfl

end Gilbert.ERTransfer
#print axioms Gilbert.ERTransfer.reduction
