import Mathlib

/-! Series step in the distance-sublevel algorithm. Intervals are represented
by their sets of nonnegative real points. The larger-length child is first. -/
namespace Gilbert.IntervalCharge

def Joins (f : ℝ → ℕ) (a : ℕ) (u v : ℝ) : Prop :=
  ∀ t, min u v ≤ t → t ≤ max u v → f t ≤ a

def Tri (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ y+z ∧ y ≤ x+z ∧ z ≤ x+y

structure Ticket (f g h : ℝ → ℕ) where
  c : ℕ
  x : ℝ
  y : ℝ
  z : ℝ
  C : Set ℝ
  dom : y ≤ x
  triangle : Tri x y z
  mem : z ∈ C
  feasible : f x + g y ≤ c
  least : ∀ u v w, w ∈ C → Tri u v w → f x + g y ≤ f u + g v
  connected : ∀ u ∈ C, ∀ v ∈ C, Joins h c u v
  closed : ∀ u ∈ C, ∀ v, 0 ≤ v → Joins h c u v → v ∈ C

variable {f g h : ℝ → ℕ}
def Ticket.a (p : Ticket f g h) := p.c - g p.y

lemma Ticket.eqCost (p : Ticket f g h) : p.c = p.a + g p.y := by
  have := p.feasible
  unfold Ticket.a
  omega

lemma Ticket.hit (p : Ticket f g h)
    (compose : ∀ x y z, Tri x y z → h z ≤ f x + g y)
    (t : ℝ) (ht : p.x ≤ t) (seg : Joins f p.a p.x t) : t ∈ p.C := by
  have hd := p.dom
  obtain ⟨x0,y0,z0,hx,hy,hz⟩ := p.triangle
  have xC : p.x ∈ p.C := by
    apply p.closed p.z p.mem p.x x0
    intro s hs hs'
    apply le_trans (compose p.x p.y s ?_) p.feasible
    unfold Tri
    rcases le_total p.z p.x with h | h
    · rw [min_eq_left h] at hs
      rw [max_eq_right h] at hs'
      exact ⟨x0,y0,by linarith,by linarith,by linarith,by linarith⟩
    · rw [min_eq_right h] at hs
      rw [max_eq_left h] at hs'
      exact ⟨x0,y0,by linarith,by linarith,by linarith,by linarith⟩
  apply p.closed p.x xC t (x0.trans ht)
  intro s hs hs'
  have ha := seg s hs hs'
  rw [min_eq_left ht] at hs
  apply le_trans (compose s p.y s ⟨by linarith,y0,by linarith,by linarith,by linarith,by linarith⟩)
  exact (Nat.add_le_add_right ha _).trans p.eqCost.ge

lemma triMax {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) : Tri x y (max x y) := by
  unfold Tri
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact ⟨a,b,b,by linarith,by linarith,by linarith⟩
  · rw [max_eq_left h]; exact ⟨a,b,a,by linarith,by linarith,by linarith⟩

lemma Ticket.minChild (p : Ticket f g h)
    (compose : ∀ x y z, Tri x y z → h z ≤ f x + g y)
    (u : ℝ) (u0 : 0 ≤ u) (seg : Joins f p.a p.x u) : f p.x ≤ f u := by
  let v := max u p.y
  have y0 := p.triangle.2.1
  have x0 := p.triangle.1
  have hd := p.dom
  have xC : p.x ∈ p.C := by
    apply p.hit compose p.x le_rfl
    intro s a b
    rw [min_self] at a
    rw [max_self] at b
    rw [le_antisymm b a]
    exact seg p.x (min_le_left _ _) (le_max_left _ _)
  have vC : v ∈ p.C := by
    apply p.closed p.x xC v (u0.trans (le_max_left _ _))
    intro s a b
    have h1 : min p.x u ≤ min p.x v := min_le_min le_rfl (le_max_left _ _)
    have h2 : max p.x v ≤ max p.x u := max_le (le_max_left _ _)
      (max_le (le_max_right _ _) (hd.trans (le_max_left _ _)))
    have k := seg s (h1.trans a) (b.trans h2)
    have sy : p.y ≤ s := (le_min hd (le_max_right _ _)).trans a
    have tri := triMax (y0.trans sy) y0
    rw [max_eq_left sy] at tri
    exact (compose _ _ _ tri).trans ((Nat.add_le_add_right k _).trans p.eqCost.ge)
  exact Nat.le_of_add_le_add_right (p.least u p.y v vC (triMax u0 y0))

/-- Same side, same residual budget, same child component implies same
output budget and overlapping output components. -/
theorem collision (p q : Ticket f g h)
    (compose : ∀ x y z, Tri x y z → h z ≤ f x + g y)
    (ha : p.a = q.a) (seg : Joins f p.a p.x q.x) :
    p.c = q.c ∧ ∃ w, w ∈ p.C ∧ w ∈ q.C := by
  let t := max p.x q.x
  have hp : t ∈ p.C := by
    apply p.hit compose t (le_max_left _ _)
    intro s hs he
    rw [min_eq_left (le_max_left p.x q.x : p.x ≤ t)] at hs
    rw [max_eq_right (le_max_left p.x q.x : p.x ≤ t)] at he
    exact seg s ((min_le_left _ _).trans hs) he
  have hq : t ∈ q.C := by
    apply q.hit compose t (le_max_right _ _)
    intro s hs he
    rw [min_eq_left (le_max_right p.x q.x : q.x ≤ t)] at hs
    rw [max_eq_right (le_max_right p.x q.x : q.x ≤ t)] at he
    rw [← ha]
    exact seg s ((min_le_right _ _).trans hs) he
  have a := p.minChild compose q.x q.triangle.1 seg
  have b := q.minChild compose p.x p.triangle.1 (by
    unfold Joins; rw [← ha, min_comm, max_comm]; exact seg)
  -- For unequal budgets the cheaper component is contained in the other.
  have ip := p.eqCost
  have iq := q.eqCost
  have inc : ∀ (u v : Ticket f g h), u.c ≤ v.c → t ∈ u.C → t ∈ v.C → u.z ∈ v.C := by
    intro u v huv htu htv
    apply v.closed t htv u.z u.triangle.2.2.1
    intro w hw hw'
    exact (u.connected t htu u.z u.mem w hw hw').trans huv
  refine ⟨?_, t, hp, hq⟩
  rcases le_total p.c q.c with hl | hl
  · have := q.least p.x p.y p.z (inc p q hl hp hq) p.triangle
    omega
  · have := p.least q.x q.y q.z (inc q p hl hq hp) q.triangle
    omega

end Gilbert.IntervalCharge

#print axioms Gilbert.IntervalCharge.collision
