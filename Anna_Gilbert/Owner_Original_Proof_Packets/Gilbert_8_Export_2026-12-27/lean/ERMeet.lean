import ERLarge
/-! Uniform connection of pairs of large layers. We allow every pair
of vertices and every pair of radii below n. -/
namespace Gilbert.ERMeet
open Gilbert.ERLaw Gilbert.ERWires Gilbert.ERFrontier Gilbert.ERGrowth
open Gilbert.ERCounts Gilbert.ERTilt Filter Finset Real SimpleGraph
open scoped Classical Topology

def Meeting (n : ℕ) (b : SampleSpace n) :=
  ∀ (x y : Fin n) (r t : ℕ), r < n → t < n →
    12*(n:ℝ)*log n ≤ ((layer b x r).card:ℝ)*(layer b y t).card →
    (graph b).dist x y ≤ r+t+1

variable {n : ℕ}

lemma reach {b : SampleSpace n} {x y v u : Fin n} {r t : ℕ}
    (a : v ∈ seen b x (r+1)) (h : u ∈ seen b y (t+1))
    (e : v=u ∨ (graph b).Adj v u) : (graph b).dist x y ≤ r+t+1 := by
  obtain ⟨p,l⟩ := (mem_filter.mp a).2
  obtain ⟨q,k⟩ := (mem_filter.mp h).2
  rcases e with rfl|e
  · have z := dist_le (p.reverse.append q)
    rw [Walk.length_append,Walk.length_reverse] at z; omega
  · have z := dist_le (p.reverse.append (q.cons e))
    rw [Walk.length_append,Walk.length_reverse,Walk.length_cons] at z; omega

lemma finite (lam : ℝ) (a : 1 < lam) (m : lam ≤ n) :
    (∑ b : SampleSpace n, if ¬ Meeting n b then weight lam b else 0) ≤ exp (-(2*log n)) := by
  let d := 12*(n:ℝ)*log n
  let P := fun i : Fin n × Fin n × Fin n × Fin n =>
    apart i.1 i.2.1 i.2.2.1 i.2.2.2 d
  have l : 0 < lam := zero_lt_one.trans a
  have np := l.trans_le m
  have u (i) : risk lam (P i) ≤ exp (-(6*log n)) := by
    apply le_trans (disconnected i.1 i.2.1 i.2.2.1 i.2.2.2 lam d)
    apply exp_le_exp.mpr; apply neg_le_neg
    have k : exp (-1) ≤ 1/2 := by
      rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [add_one_le_exp (1:ℝ)])
    have t := mul_le_mul a.le (show 1/2 ≤ 1-exp (-1) by linarith) (by norm_num) l.le
    rw [exact_parameter l m,show d*(lam/n*(1-exp (-1))) =
      12*log n*(lam*(1-exp (-1))) by unfold d; field_simp]
    nlinarith [mul_le_mul_of_nonneg_left t (log_nonneg (a.le.trans m))]
  have good (b) (h : ∀ i, ¬ P i b) : Meeting n b := by
    intro x y r t hr ht k
    by_contra z
    apply h (x,y,⟨r,hr⟩,⟨t,ht⟩)
    exact ⟨disjoint_left.mpr (fun _ p q => z (reach p q (Or.inl rfl))),k,
      fun _ p _ q e => z (reach (mem_sdiff.mp p).1 (mem_sdiff.mp q).1 (Or.inr e))⟩
  have z := union_bound lam P _ good u
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at z
  refine z.trans (le_of_eq ?_)
  rw [show -(2*log n) = log n+(log n+(log n+log n))+ -(6*log n) by ring]
  simp only [exp_add,exp_log np]

theorem meeting (lam : ℝ) (a : 1 < lam) : Raw lam Meeting := by
  intro ξ h
  have l := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have p := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (l.const_mul_atTop (show (0:ℝ)<2 by norm_num)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop lam),
    p.eventually (gt_mem_nhds h)] with n m low
  exact (finite lam a m).trans_lt low

lemma layer_large (b : SampleSpace n) (x : Fin n) (r : ℕ) :
    ∃ i ≤ r, (seen b x (r+1)).card ≤ (r+1)*(layer b x i).card := by
  obtain ⟨i,m,h⟩ := exists_max_image (range (r+1)) (fun i => (layer b x i).card)
    ⟨0,by simp⟩
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp m),?_⟩
  have p : ∀ j ≤ r+1, (seen b x j).card ≤ j*(layer b x i).card := by
    intro j
    induction j with
    | zero => intro _; simp [seen]
    | succ j ih =>
      intro t
      have k := ih (by omega)
      have f := h j (mem_range.mpr t)
      have g : seen b x (j+1) ⊆ seen b x j ∪ layer b x j := by
        intro v a
        by_cases d : v ∈ seen b x j
        · exact mem_union_left _ d
        · exact mem_union_right _ (mem_sdiff.mpr ⟨a,d⟩)
      rw [Nat.succ_mul]
      exact (card_le_card g).trans ((card_union_le _ _).trans (Nat.add_le_add k f))
  exact p _ le_rfl

end Gilbert.ERMeet
#print axioms Gilbert.ERMeet.meeting
