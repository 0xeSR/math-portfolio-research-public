import JointExtremum
/-! Derive the initial form and the all-minimizers tests from the actual
action and the latest timestamps. At an ordinary tie the timestamp is
the maximum among all attaining parents. -/
namespace Gilbert.JointOrigins
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement Gilbert.JointRun
open Gilbert.JointThreshold Gilbert.JointExtremum Gilbert.JointStrict

variable {K w : ℝ} {p q : State} {o : Order3}

lemma third : other o.x o.z = o.y := by
  have := o.xy; have := o.xz; have := o.yz
  simp only [ne_eq, Fin.ext_iff,other] at *
  omega

theorem first (t : Triangle p) (eq : Equations K p q (.upper o.z w))
    (d : q.d o.y = p.d o.x+w) (r : q.r o.y = p.r o.x-w) (pos : 0 < q.r o.y) :
    form o (p.d o.x) (p.r o.x) w (q.r o.z) q ∧ w < p.r o.x ∧
    p.r o.x ≤ p.d o.x ∧ q.r o.z ≤ w := by
  have c := cap_of_eq t eq
  have g := c.decrease o.y
  have h := c.increase o.y
  have l := t o.y o.x o.z o.xy.symm o.yz o.xz
  have u := c.pos
  obtain ⟨x,y⟩ := eq.2 o.x
  rw [if_neg o.xz,third (o:=o)] at x y
  have z := (eq.2 o.z).1
  rw [if_pos rfl,min_eq_right (by linarith)] at z
  rw [min_eq_left (by linarith)] at x
  rw [max_eq_left (by linarith)] at y
  exact ⟨⟨x,d,z,y,r,rfl⟩,by linarith,p.valid _,(q.valid _).trans c.cap⟩

noncomputable def stampD (K : ℝ) (t : ℕ) (p P : State) (b : Slot → ℕ) (i : Slot) : Action → ℕ
  | .upper c v => max (if P.d i = p.d i then b i else 0)
      (if i = c then (if P.d i = v then t else 0)
       else if P.d i = p.d (other i c)+v then b (other i c) else 0)
  | .keep c _ => if i = c then b i else if P.d i = K then t else b i
  | .remove c _ => if i = c then b i else t
  | .lower _ _ => b i
  | .skip => b i

noncomputable def stampR (t : ℕ) (p P : State) (b : Slot → ℕ) (i : Slot) : Action → ℕ
  | .upper c v => max (if P.r i = p.r i then b i else 0)
      (if i = c then 0 else if P.r i = p.r (other i c)-v then b (other i c) else 0)
  | .lower c v => if P.r i = (if i = c then v else v - p.d (other i c)) then t else b i
  | .keep c v => if i = c then b i else
      if P.r i = 0 ∨ P.r i = v - p.d i then t else b i
  | .remove c _ => if i = c then b i else t
  | .skip => b i

variable {a : ℕ → Action} {P : ℕ → State} {n cut : ℕ} {d r : ℕ → Slot → ℕ}

structure Labels (K : ℝ) (o : Order3) (P : ℕ → State) (a : ℕ → Action)
    (n cut : ℕ) (d r : ℕ → Slot → ℕ) : Prop where
  cap : cut ≤ d 0 o.z
  stepD : ∀ t, t < n → ∀ i, d (t+1) i = stampD K (cut+t+1) (P t) (P (t+1)) (d t) i (a t)
  stepR : ∀ t, t < n → ∀ i, r (t+1) i = stampR (cut+t+1) (P t) (P (t+1)) (r t) i (a t)

lemma oldD (l : Labels K o P a n cut d r) (t : ℕ) (ht : t ≤ n) (i : Slot)
    (h : d t i < cut) : pastD K o.z P a t i := by
  induction t generalizing i with
  | zero =>
    intro e
    rw [e] at h
    exact l.cap.not_gt h
  | succ t ih =>
    rw [l.stepD t ht] at h
    rw [pastD]
    specialize ih (by omega)
    cases op : a t with
    | upper c v =>
      rw [op,stampD,max_lt_iff] at h
      refine ⟨fun k => ih _ (by simpa only [if_pos k] using h.1),?_⟩
      split
      · next e =>
        intro u
        have := h.2
        rw [if_pos e,if_pos u] at this
        omega
      · next e =>
        intro u
        exact ih _ (by simpa only [if_neg e,if_pos u] using h.2)
    | keep c v =>
      rw [op,stampD] at h
      refine ⟨ih _ ?_,?_⟩
      · split_ifs at h <;> omega
      · intro u z; rw [if_neg u,if_pos z] at h; omega
    | remove c v =>
      rw [op,stampD] at h
      by_cases z : i = c
      · exact ⟨z,ih _ (by simpa [z] using h)⟩
      · rw [if_neg z] at h; omega
    | lower | skip => rw [op,stampD] at h; exact ih i h

lemma oldR (l : Labels K o P a n cut d r) (t : ℕ) (ht : t ≤ n) (i : Slot)
    (h : r t i ≤ cut) : pastR P a t i := by
  induction t generalizing i with
  | zero => exact True.intro
  | succ t ih =>
    rw [l.stepR t ht] at h
    rw [pastR]
    specialize ih (by omega)
    cases op : a t with
    | upper c v =>
      rw [op,stampR,max_le_iff] at h
      exact ⟨fun k => ih _ (by simpa only [if_pos k] using h.1),
        fun e u => ih _ (by simpa only [if_neg e,if_pos u] using h.2)⟩
    | keep c v =>
      rw [op,stampR] at h
      refine ⟨ih _ ?_,?_⟩
      · split_ifs at h <;> omega
      · intro u z; rw [if_neg u,if_pos (Or.inr z)] at h; omega
    | remove c v =>
      rw [op,stampR] at h
      by_cases z : i = c
      · exact ⟨z,ih _ (by simpa [z] using h)⟩
      · rw [if_neg z] at h; omega
    | lower c v =>
      rw [op,stampR] at h
      refine ⟨ih _ ?_,?_⟩
      · split_ifs at h <;> omega
      · intro z; rw [if_pos z] at h; omega
    | skip => rw [op,stampR] at h; exact ih i h

end Gilbert.JointOrigins
#print axioms Gilbert.JointOrigins.first
#print axioms Gilbert.JointOrigins.oldD
#print axioms Gilbert.JointOrigins.oldR
