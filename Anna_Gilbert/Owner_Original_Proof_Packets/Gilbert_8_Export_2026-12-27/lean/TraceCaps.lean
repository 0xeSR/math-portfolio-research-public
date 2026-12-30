import SwapBound

/-! Extract the disjoint-step certificates at an upper cap from its
coordinate inequalities and the chosen attaining predecessors. -/
namespace Gilbert.TraceCaps
open Gilbert.SwapBound



structure Order3 where
  x : Fin 3
  y : Fin 3
  z : Fin 3
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

structure State where
  d : Fin 3 → ℝ
  r : Fin 3 → ℝ
  valid : ∀ i, r i ≤ d i
  closed : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → r i ≤ r j + d k

def mix (p : State) (a : Order3) (h : 0 < p.r a.y) : Mixed :=
  ⟨p.d a.x,p.d a.y,p.d a.z,p.r a.x,p.r a.y,p.valid _,h,
    p.closed _ _ _ a.xy.symm a.yz a.xz⟩

def rr (p : State) (a : Order3) (h : 0 < p.r a.x) (k : 0 < p.r a.y) : RR :=
  ⟨p.r a.x,p.r a.y,p.r a.z,h,k⟩

structure Cap (p q : State) (c : Fin 3) (w : ℝ) : Prop where
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p.d i ≤ p.d j + p.d k
  pos : 0 < w
  cap : q.d c ≤ w
  decrease : ∀ i, q.d i ≤ p.d i
  increase : ∀ i, p.r i ≤ q.r i

/-- The stay on the capped slot is allowed for D only below the cap.
At equality the chosen D is born, so the old D trace ends. -/
def DStep (p q : State) (c : Fin 3) (w : ℝ) (i j : Fin 3) : Prop :=
  (i = j ∧ q.d j = p.d i ∧ (i = c → p.d i < w)) ∨
  (i ≠ j ∧ i ≠ c ∧ j ≠ c ∧ q.d j = p.d i + w)

def RStep (p q : State) (c : Fin 3) (w : ℝ) (i j : Fin 3) : Prop :=
  (i = j ∧ q.r j = p.r i) ∨
  (i ≠ j ∧ i ≠ c ∧ j ≠ c ∧ q.r j = p.r i - w)

def moves (a b : Order3) : ℕ :=
  (if a.x = b.x then 0 else 1) + (if a.y = b.y then 0 else 1)

variable {p q : State} {a b : Order3} {c : Fin 3} {w : ℝ}

lemma single_slots (x : a.x ≠ b.x) (u : a.x ≠ c) (v : b.x ≠ c) (y : a.y = b.y) :
    b.x = a.z ∧ b.z = a.x ∧ c = a.y := by
  have := a.xy; have := a.xz; have := a.yz
  have := b.xy; have := b.xz; have := b.yz
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma right_slots (x : a.x = b.x) (y : a.y ≠ b.y) (u : a.y ≠ c) (v : b.y ≠ c) :
    b.y = a.z ∧ b.z = a.y ∧ c = a.x := by
  have := a.xy; have := a.xz; have := a.yz
  have := b.xy; have := b.xz; have := b.yz
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma swap_slots (_x : a.x ≠ b.x) (u : a.x ≠ c) (v : b.x ≠ c)
    (y : a.y ≠ b.y) (i : a.y ≠ c) (j : b.y ≠ c) :
    b.x = a.y ∧ b.y = a.x ∧ b.z = c := by
  have := a.xy; have := b.xy; have := b.xz; have := b.yz
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma stay_slot (x : a.x = b.x) (y : a.y = b.y) : b.z = a.z := by
  have := a.xy; have := a.xz; have := a.yz
  have := b.xy; have := b.xz; have := b.yz
  simp only [ne_eq, Fin.ext_iff] at *
  omega

theorem mixed_cap (cap : Cap p q c w) (h : 0 < p.r a.y) (k : 0 < q.r b.y)
    (D : DStep p q c w a.x b.x) (R : RStep p q c w a.y b.y) :
    MixedStep (mix p a h) (mix q b k) (moves a b) := by
  rcases D with ⟨x,dx,birth⟩|⟨x,u,v,dx⟩ <;>
    rcases R with ⟨y,ry⟩|⟨y,i,j,ry⟩
  · rw [moves,if_pos x,if_pos y]
    have z := stay_slot x y
    apply MixedStep.stay 0 0 0 <;> simp only [mix,add_zero,sub_zero]
    · exact le_rfl
    · exact dx
    · exact ry
    · rw [y]; exact cap.decrease _
    · rw [z]; exact cap.decrease _
    · rw [x]; exact cap.increase _
  · obtain ⟨e,_,f⟩ := right_slots x y i j
    have l := p.closed _ _ _ a.yz a.xy.symm a.xz.symm
    have t := cap.increase b.y
    rw [e] at ry t
    linarith [birth f.symm]
  · rw [moves,if_neg x,if_pos y]
    obtain ⟨e,f,g⟩ := single_slots x u v y
    apply MixedStep.single w cap.pos dx <;> simp only [mix]
    · rw [← e]; exact cap.decrease _
    · rw [f]; exact cap.decrease _
    · rw [← y,← g]; exact cap.cap
  · rw [moves,if_neg x,if_neg y]
    obtain ⟨e,f,g⟩ := swap_slots x u v y i j
    refine MixedStep.swap w cap.pos dx ?_ ry ?_ ?_ ?_ ?_ <;> simp only [mix]
    · rw [← e]; exact cap.decrease _
    · rw [← f]; exact cap.increase _
    · rw [g]; exact cap.cap
    · rw [f]; exact cap.decrease _
    · rw [e]; exact cap.increase _

theorem demand_cap (cap : Cap p q c w)
    (hx : 0 < p.r a.x) (hy : 0 < p.r a.y) (kx : 0 < q.r b.x) (ky : 0 < q.r b.y)
    (X : RStep p q c w a.x b.x) (Y : RStep p q c w a.y b.y) :
    RRStep (rr p a hx hy) (rr q b kx ky) (moves a b) := by
  rcases X with ⟨x,rx⟩|⟨x,u,v,rx⟩ <;>
    rcases Y with ⟨y,ry⟩|⟨y,i,j,ry⟩
  · rw [moves,if_pos x,if_pos y]
    have z := stay_slot x y
    apply RRStep.stay 0 0 0 <;> simp only [rr,add_zero,sub_zero]
    · exact le_rfl
    · exact rx
    · exact ry
    · rw [z]; exact cap.increase _
  · rw [moves,if_pos x,if_neg y]
    obtain ⟨e,f,g⟩ := right_slots x y i j
    apply RRStep.right w cap.pos ry <;> simp only [rr]
    · rw [← e]; exact cap.increase _
    · rw [← x,← g]; exact (q.valid _).trans cap.cap
    · rw [f]; exact cap.increase _
  · rw [moves,if_neg x,if_pos y]
    obtain ⟨e,f,g⟩ := single_slots x u v y
    apply RRStep.left w cap.pos rx <;> simp only [rr]
    · rw [← e]; exact cap.increase _
    · rw [← y,← g]; exact (q.valid _).trans cap.cap
    · rw [f]; exact cap.increase _
  · obtain ⟨e,f,_⟩ := swap_slots x u v y i j
    rw [e] at rx
    rw [f] at ry
    linarith [cap.pos,cap.increase a.x,cap.increase a.y]

theorem distance_cap (cap : Cap p q c w)
    (X : DStep p q c w a.x b.x) (Y : DStep p q c w a.y b.y) : moves a b = 0 := by
  rcases X with ⟨x,dx,bx⟩|⟨x,u,v,dx⟩ <;>
    rcases Y with ⟨y,dy,by'⟩|⟨y,i,j,dy⟩
  · simp [moves,x,y]
  · obtain ⟨_,_,e⟩ := right_slots x y i j
    have := bx e.symm
    have z : p.d b.y ≤ p.d a.y + p.d a.x := by
      exact cap.triangle _ _ _ y.symm (e ▸ j) (e ▸ i)
    linarith [cap.decrease b.y]
  · obtain ⟨_,_,e⟩ := single_slots x u v y
    have := by' e.symm
    have z : p.d b.x ≤ p.d a.x + p.d a.y :=
      cap.triangle _ _ _ x.symm (e ▸ v) (e ▸ u)
    linarith [cap.decrease b.x]
  · obtain ⟨e,f,_⟩ := swap_slots x u v y i j
    rw [e] at dx
    rw [f] at dy
    linarith [cap.pos,cap.decrease a.x,cap.decrease a.y]

end Gilbert.TraceCaps
#print axioms Gilbert.TraceCaps.mixed_cap
#print axioms Gilbert.TraceCaps.distance_cap
#print axioms Gilbert.TraceCaps.demand_cap
