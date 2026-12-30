import TraceCaps

/-! Local passage from normalized update equations to disjoint-step
certificates. Infinite upper entries are represented by a common high
cutoff K. An interrupted trace cannot continue as an ordinary arc. -/
namespace Gilbert.TraceLink
open Gilbert.TraceCaps Gilbert.SwapBound

abbrev Slot := Fin 3
inductive Action
  | upper (c : Slot) (w : ℝ)
  | lower (c : Slot) (w : ℝ)
  | keep (c : Slot) (w : ℝ)
  | remove (c : Slot) (w : ℝ)  -- w = 0 for MR or absence
  | skip

def shift (op : Action) (i : Slot) : ℝ :=
  match op with
  | .keep c w => if i = c then 0 else w
  | _ => 0

def other (i c : Slot) : Slot :=
  ⟨(3 - i.val - c.val) % 3, Nat.mod_lt _ (by decide)⟩

def Equations (K : ℝ) (p q : State) (op : Action) : Prop :=
  match op with
  | .upper c w => 0 < w ∧ ∀ i,
      q.d i = (if i = c then min (p.d i) w else min (p.d i) (p.d (other i c) + w)) ∧
      q.r i = (if i = c then p.r i else max (p.r i) (p.r (other i c) - w))
  | .lower c w => ∀ i, q.d i = p.d i ∧
      q.r i = (if i = c then max (p.r i) w else max (p.r i) (w - p.d (other i c)))
  | .keep c w => 0 < w ∧ ∀ i,
      q.d i = (if i = c then p.d i else min K (p.d i + w)) ∧
      q.r i = (if i = c then p.r i else max 0 (max (p.r i - w) (w - p.d i)))
  | .remove c w => ∀ i,
      q.d i = (if i = c then p.d i else K) ∧
      q.r i = (if i = c then p.r i else max 0 (w - p.d i))
  | .skip => q = p

/-- Ordinary arc, including numerical attainment. The rebirth condition
uses strict inequality on the capped distance only. -/
def Follows (p q : State) (op : Action) (d : Bool) (i j : Slot) : Prop :=
  match op with
  | .upper c w => if d then DStep p q c w i j else RStep p q c w i j
  | _ => i = j ∧ (∀ c w, op = .remove c w → i = c) ∧
      (if d then q.d j = p.d i + shift op i else q.r j = p.r i - shift op i)

variable {K : ℝ} {p q : State} {op : Action} {a b : Order3}

def Triangle (p : State) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p.d i ≤ p.d j + p.d k

lemma cap_of_eq {c : Slot} {w : ℝ} (tr : Triangle p)
    (eq : Equations K p q (.upper c w)) : Cap p q c w := by
  obtain ⟨pos,h⟩ := eq
  refine ⟨tr,pos,?_,?_,?_⟩
  · rw [(h c).1, if_pos rfl]; exact min_le_right _ _
  · intro i
    rw [(h i).1]
    split <;> exact min_le_left _ _
  · intro i
    rw [(h i).2]
    split
    · exact le_rfl
    · exact le_max_left _ _

lemma quiet (eq : Equations K p q op) (nc : ∀ c w, op ≠ .upper c w)
    {d e : Bool} (X : Follows p q op d a.x b.x) (Y : Follows p q op e a.y b.y) :
    a.x = b.x ∧ a.y = b.y ∧
    shift op a.z ≤ shift op a.x + shift op a.y ∧
    (∀ i, q.d i ≤ p.d i + shift op i ∧ p.r i - shift op i ≤ q.r i) ∧
    (if d then q.d b.x = p.d a.x + shift op a.x else q.r b.x = p.r a.x - shift op a.x) ∧
    (if e then q.d b.y = p.d a.y + shift op a.y else q.r b.y = p.r a.y - shift op a.y) := by
  cases op with
  | upper c w => exact (nc c w rfl).elim
  | remove c w =>
    have x := X.2.1 c w rfl
    have y := Y.2.1 c w rfl
    exact (a.xy (x.trans y.symm)).elim
  | skip =>
    refine ⟨X.1,Y.1,by simp [shift],?_,X.2.2,Y.2.2⟩
    change q = p at eq
    simp [eq, shift]
  | lower c w =>
    refine ⟨X.1,Y.1,by simp [shift],?_,X.2.2,Y.2.2⟩
    intro i
    rw [(eq i).1,(eq i).2]
    simp [shift]
    split <;> exact le_max_left _ _
  | keep c w =>
    obtain ⟨pos,h⟩ := eq
    refine ⟨X.1,Y.1,?_,?_,X.2.2,Y.2.2⟩
    · have ne := a.xy
      simp only [shift]
      split_ifs <;> first | linarith | grind
    · intro i
      rw [(h i).1,(h i).2]
      by_cases u : i = c
      · simp [u,shift]
      · simp only [shift,if_neg u]
        exact ⟨min_le_right _ _,(le_max_left _ _).trans (le_max_right _ _)⟩

theorem mixed (tr : Triangle p) (eq : Equations K p q op)
    (hy : 0 < p.r a.y) (ky : 0 < q.r b.y)
    (X : Follows p q op true a.x b.x) (Y : Follows p q op false a.y b.y) :
    MixedStep (mix p a hy) (mix q b ky) (moves a b) := by
  by_cases cap : ∃ c w, op = .upper c w
  · obtain ⟨c,w,rfl⟩ := cap
    exact mixed_cap (cap_of_eq tr eq) hy ky (by simpa [Follows] using X) (by simpa [Follows] using Y)
  push_neg at cap
  obtain ⟨x,y,mo,h,dx,ry⟩ := quiet eq cap X Y
  have z := stay_slot x y
  rw [moves,if_pos x,if_pos y]
  refine MixedStep.stay _ _ _ mo dx ry ?_ ?_ ?_
  · simp only [mix,← y]; exact (h _).1
  · simp only [mix,z]; exact (h _).1
  · simp only [mix,← x]; exact (h _).2

theorem demands (tr : Triangle p) (eq : Equations K p q op)
    (hx : 0 < p.r a.x) (hy : 0 < p.r a.y) (kx : 0 < q.r b.x) (ky : 0 < q.r b.y)
    (X : Follows p q op false a.x b.x) (Y : Follows p q op false a.y b.y) :
    RRStep (rr p a hx hy) (rr q b kx ky) (moves a b) := by
  by_cases cap : ∃ c w, op = .upper c w
  · obtain ⟨c,w,rfl⟩ := cap
    exact demand_cap (cap_of_eq tr eq) hx hy kx ky
      (by simpa [Follows] using X) (by simpa [Follows] using Y)
  push_neg at cap
  obtain ⟨x,y,mo,h,rx,ry⟩ := quiet eq cap X Y
  have z := stay_slot x y
  rw [moves,if_pos x,if_pos y]
  refine RRStep.stay _ _ _ mo rx ry ?_
  simp only [rr,z]; exact (h _).2

theorem distances (tr : Triangle p) (eq : Equations K p q op)
    (X : Follows p q op true a.x b.x) (Y : Follows p q op true a.y b.y) : moves a b = 0 := by
  by_cases cap : ∃ c w, op = .upper c w
  · obtain ⟨c,w,rfl⟩ := cap
    exact distance_cap (cap_of_eq tr eq) (by simpa [Follows] using X) (by simpa [Follows] using Y)
  push_neg at cap
  obtain ⟨x,y,_⟩ := quiet eq cap X Y
  simp [moves,x,y]

end Gilbert.TraceLink
#print axioms Gilbert.TraceLink.mixed
#print axioms Gilbert.TraceLink.demands
#print axioms Gilbert.TraceLink.distances
