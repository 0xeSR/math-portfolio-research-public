import Suffix

/-! Between two joint switches, the distance and the demand have the
same stationary slot. Before the first deletion all motion is scheduled. -/
namespace Gilbert.JointRun
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement

def intact (a : ℕ → Action) (t : ℕ) : Prop :=
  ∀ s, s < t → ∀ c v, a s ≠ .remove c v

structure Run (n : ℕ) (o : Order3) (K A w H : ℝ)
    (p : ℕ → State) (a : ℕ → Action) : Prop where
  pos : 0 < w
  big : w ≤ A
  init : (p 0).d o.x = A ∧ (p 0).d o.y = A+w ∧ (p 0).d o.z = w ∧
    (p 0).r o.z = H ∧ H ≤ w
  closed : ∀ t, t ≤ n → Triangle (p t)
  eq : ∀ t, t < n → Equations K (p t) (p (t+1)) (a t)
  pass : ∀ t, t < n → Pass (p t) (a t)
  stays : ∀ t, t < n → Follows (p t) (p (t+1)) (a t) true o.y o.y
  next : ∃ j, j ≠ o.y ∧ (p n).d o.y ≤ (p n).d j

def motion (a : ℕ → Action) (i : Slot) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, shift (a s) i

variable {n t : ℕ} {o : Order3} {K A w H : ℝ} {p : ℕ → State} {a : ℕ → Action}

lemma slots (o : Order3) (i : Slot) : i = o.x ∨ i = o.y ∨ i = o.z := by
  have := o.xy; have := o.xz; have := o.yz
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma motion_succ (a : ℕ → Action) (i : Slot) (t : ℕ) :
    motion a i (t+1) = motion a i t + shift (a t) i :=
  Finset.sum_range_succ _ _

lemma step {P Q : State} {op : Action} (tr : Triangle P)
    (eq : Equations K P Q op) (s : Follows P Q op true o.y o.y)
    (del : ∀ c v, op ≠ .remove c v) :
    (∀ i, Q.d i ≤ P.d i + shift op i ∧ P.r i - shift op i ≤ Q.r i ∧ 0 ≤ shift op i) ∧
    Q.d o.y = P.d o.y + shift op o.y ∧
    shift op o.x ≤ shift op o.y + shift op o.z := by
  cases op with
  | remove c v => exact (del c v rfl).elim
  | skip =>
    change Q = P at eq
    simp [eq,shift]
  | upper c v =>
    have h := cap_of_eq tr eq
    have u : DStep P Q c v o.y o.y := s
    rcases u with u|u
    · simp [shift,h.decrease,h.increase,u.2.1]
    · exact (u.1 rfl).elim
  | lower c v =>
    refine ⟨fun i => ?_,by simpa [shift] using (eq o.y).1,by simp [shift]⟩
    simp only [shift,add_zero,sub_zero,(eq i).1,(eq i).2]
    split <;> exact ⟨le_rfl,le_max_left _ _,le_rfl⟩
  | keep c v =>
    obtain ⟨hv,g⟩ := eq
    refine ⟨fun i => ?_,s.2.2,?_⟩
    · simp only [shift,(g i).1,(g i).2]
      split
      · simp
      · exact ⟨min_le_right _ _,(le_max_left _ _).trans (le_max_right _ _),hv.le⟩
    · have yz := o.yz
      simp only [shift]
      split_ifs <;> first | linarith | grind

lemma bounds (r : Run n o K A w H p a) (ht : t ≤ n) (f : intact a t) :
    (p t).d o.x ≤ A+motion a o.x t ∧
    (p t).d o.y = A+w+motion a o.y t ∧
    (p t).d o.z ≤ w+motion a o.z t ∧
    H-motion a o.z t ≤ (p t).r o.z ∧
    motion a o.x t ≤ motion a o.y t + motion a o.z t ∧ 0 ≤ motion a o.y t := by
  induction t with
  | zero =>
    obtain ⟨x,y,z,h,_⟩ := r.init
    simp [motion,x,y,z,h]
  | succ t ih =>
    obtain ⟨x,y,z,h,d,b⟩ := ih (by omega) (fun s l => f s (by omega))
    obtain ⟨g,v,u⟩ := step (o:=o) (r.closed t (by omega)) (r.eq t ht) (r.stays t ht)
      (f t (by omega))
    simp only [motion_succ]
    exact ⟨by linarith only [x,(g o.x).1],by linarith only [y,v],
      by linarith only [z,(g o.z).1],by linarith only [h,(g o.z).2.1],
      by linarith only [d,u],add_nonneg b (g o.y).2.2⟩

lemma expires (r : Run n o K A w H p a) (f : intact a n) :
    w ≤ motion a o.z n := by
  obtain ⟨x,y,z,_,d,b⟩ := bounds r le_rfl f
  obtain ⟨j,jy,g⟩ := r.next
  rcases slots o j with h|h|h
  · rw [h] at g; linarith
  · exact (jy h).elim
  · rw [h] at g; linarith [r.big]

lemma cap (r : Run n o K A w H p a) (ht : t < n) (f : intact a t)
    {c : Slot} {v : ℝ} (e : a t = .upper c v) : H ≤ v + motion a o.z t := by
  have g := r.eq t ht
  rw [e] at g
  have d := cap_of_eq (r.closed t ht.le) g
  have m := r.pass t ht
  rw [e] at m
  change (p t).r c ≤ v at m
  obtain ⟨_,y,z,h,_,b⟩ := bounds r ht.le f
  have t1 := r.closed (t+1) ht o.y o.x o.z o.xy.symm o.yz o.xz
  have s := r.stays t ht
  rw [e] at s
  have s' : DStep (p t) (p (t+1)) c v o.y o.y := s
  rcases s' with ⟨_,u,_⟩|s'
  · have dc := d.cap
    have dz := d.decrease o.z
    have mz : 0 ≤ motion a o.z t := by
      unfold motion
      apply Finset.sum_nonneg
      intro i hi
      have l := Finset.mem_range.mp hi
      exact ((step (o:=o) (r.closed i (by omega)) (r.eq i (by omega))
        (r.stays i (by omega)) (f i l)).1 o.z).2.2
    rcases slots o c with k|k|k
    · rw [k] at dc; linarith [r.big,r.init.2.2.2.2,r.pos]
    · rw [k] at dc; linarith [r.big,r.init.2.2.2.2,r.pos]
    · rw [k] at m; linarith
  · exact (s'.1 rfl).elim

end Gilbert.JointRun
#print axioms Gilbert.JointRun.cap
#print axioms Gilbert.JointRun.expires
