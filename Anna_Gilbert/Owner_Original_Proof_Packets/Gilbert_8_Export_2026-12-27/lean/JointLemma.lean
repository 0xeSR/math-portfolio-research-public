import JointOrigins
/-! Two actual switches bracket a normalized sequence of actions. The
chosen distance predates the first switch and the demand takes no new
mark. In a maximal history the two extremal conclusions hold. -/
namespace Gilbert.JointLemma
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement Gilbert.JointRun
open Gilbert.JointThreshold Gilbert.JointExtremum Gilbert.JointOrigins

theorem switches {n cut : ℕ} {p : State} {P : ℕ → State} {o : Order3}
    {K w : ℝ} {T : ℕ → Finset State} {a : ℕ → Action}
    {d r : ℕ → Slot → ℕ}
    (pre : Triangle p) (act : Equations K p (P 0) (.upper o.z w))
    (D : (P 0).d o.y = p.d o.x+w) (R : (P 0).r o.y = p.r o.x-w)
    (pos : 0 < (P 0).r o.y)
    (tr : ∀ t, t ≤ n → Triangle (P t))
    (nn : ∀ t, t ≤ n → ∀ i, 0 ≤ (P t).r i)
    (eq : ∀ t, t < n → Equations K (P t) (P (t+1)) (a t))
    (pass : ∀ t, t < n → Pass (P t) (a t))
    (still : ∀ t, t < n → Follows (P t) (P (t+1)) (a t) true o.y o.y)
    (labels : Labels K o P a n cut d r)
    (old : d n o.y < cut) (unmarked : r n o.y ≤ cut)
    (mem : P 0 ∈ T 0)
    (step : ∀ t, t < n → ∀ q ∈ T t, Pass q (a t) →
      ∃ Q ∈ T (t+1), Equations K q Q (a t))
    (last : PrefixPruning.Best (T n) (P n))
    {Q : State} {c j : Slot} {v : ℝ}
    (cap : Equations K (P n) Q (.upper c v)) (sw : j ≠ o.y)
    (d2 : Q.d j = (P n).d o.y + v) (r2 : Q.r j = (P n).r o.y - v)
    (S : ℕ → ℝ) (schedule : ∀ t, t < n → intact a t → S t = motion a o.z t) :
    ∃ h, Available a n w S h ∧ (P 0).r o.z ≤ h ∧ h ≤ w ∧
      OffsetCount.Best true {x | options o w h (T 0) x (p.r o.x)} (p.d o.x) ∧
      OffsetCount.Best false {y | options o w h (T 0) (p.d o.x) y} (p.r o.x) := by
  obtain ⟨form0,large,ab,low⟩ := first pre act D R pos
  have z := cap_of_eq (tr n le_rfl) cap
  have up : (P n).d o.y ≤ (P n).d j := by linarith only [z.decrease j,d2,z.pos]
  have down : 0 < (P n).r o.y := by
    linarith only [z.increase j,nn n le_rfl j,r2,z.pos]
  have h : Run n o K (p.d o.x) w ((P 0).r o.z) P a :=
    ⟨act.1,large.le.trans ab,⟨form0.1,D,form0.2.2.1,rfl,low⟩,
      tr,eq,pass,still,⟨j,sw,up⟩⟩
  exact lemma_two ⟨h,form0,nn,mem,step,last,oldD labels n le_rfl _ old,
    oldR labels n le_rfl _ unmarked,down⟩ S schedule

end Gilbert.JointLemma
#print axioms Gilbert.JointLemma.switches
