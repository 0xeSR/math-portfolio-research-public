import Mathlib

/-! Disjoint traces on three pairs, between marks. We rename the two occupied
pairs X,Y after each step so that the distance is always at X in the mixed
case. Z is the unoccupied pair. These are local transition certificates,
not an implementation of the path decomposition or of backtracking. -/
namespace Gilbert.SwapBound

structure Mixed where
  dx : ℝ
  dy : ℝ
  dz : ℝ
  rx : ℝ
  ry : ℝ
  valid : ry ≤ dy
  live : 0 < ry
  closure : ry ≤ rx + dz

def Guard (p : Mixed) : Prop := p.dz + p.ry ≤ p.dx
def Lock (p : Mixed) : Prop := p.dy + p.ry ≤ p.dx + p.rx

/-- In a quiet step, slides add to the selected distance and subtract
from the selected demand. Other distances can decrease and other demands
can increase. A single switch uses the occupied demand pair as the cap.
A swap uses the unoccupied pair. Indices on q are already renamed. -/
inductive MixedStep (p q : Mixed) : ℕ → Prop
  | stay (x y z : ℝ) (motion : z ≤ x+y)
      (dx : q.dx = p.dx+x) (ry : q.ry = p.ry-y)
      (dy : q.dy ≤ p.dy+y) (dz : q.dz ≤ p.dz+z) (rx : p.rx-x ≤ q.rx) :
      MixedStep p q 0
  | single (w : ℝ) (pos : 0 < w)
      (dx : q.dx = p.dx+w) (take : q.dx ≤ p.dz)
      (dz : q.dz ≤ p.dx) (cap : q.dy ≤ w) : MixedStep p q 1
  | swap (w : ℝ) (pos : 0 < w)
      (dx : q.dx = p.dx+w) (takeD : q.dx ≤ p.dy)
      (ry : q.ry = p.ry-w) (takeR : p.rx ≤ q.ry)
      (dz : q.dz ≤ w) (dy : q.dy ≤ p.dx) (rx : p.ry ≤ q.rx) :
      MixedStep p q 2

/-- Both inequalities persist during continuation without switching.
Any switch establishes both inequalities. Neither type of switch is
possible if both were already present. -/
theorem step_invariant {p q : Mixed} {k : ℕ} (s : MixedStep p q k) :
    k ≤ 2 ∧ (Guard p ∧ Lock p → k = 0) ∧
    ((Guard p ∧ Lock p) ∨ k ≠ 0 → Guard q ∧ Lock q) := by
  cases s with
  | stay x y z motion dx ry dy dz rx =>
    refine ⟨by decide,fun _ => rfl,?_⟩
    rintro (⟨g,l⟩|ne)
    · unfold Guard at g ⊢
      unfold Lock at l ⊢
      constructor <;> linarith
    · exact (ne rfl).elim
  | single w pos dx take dz cap =>
    have gp : ¬ Guard p := by unfold Guard; intro; linarith [p.live]
    have gq : Guard q := by unfold Guard; linarith [q.valid]
    have lq : Lock q := by unfold Lock; linarith [q.closure]
    exact ⟨by decide,fun h => (gp h.1).elim,fun _ => ⟨gq,lq⟩⟩
  | swap w pos dx takeD ry takeR dz dy rx =>
    have gq : Guard q := by unfold Guard; linarith [q.valid]
    have lq : Lock q := by unfold Lock; linarith
    have lp : ¬ Lock p := by unfold Lock; intro; linarith
    exact ⟨by decide,fun h => (lp h.2).elim,fun _ => ⟨gq,lq⟩⟩

inductive Run : Mixed → Mixed → ℕ → ℕ → Prop
  | nil (p : Mixed) : Run p p 0 0
  | cons {p q r : Mixed} {k n e : ℕ} (s : MixedStep p q k) (tail : Run q r n e) :
      Run p r (k+n) (min k 1 + e)

/-- At most one switch TIME, possibly with two opposite switches. -/
theorem mixed_bound {p q : Mixed} {n e : ℕ} (run : Run p q n e) :
    n ≤ 2 ∧ e ≤ 1 ∧ (Guard p ∧ Lock p → n = 0 ∧ e = 0) := by
  induction run with
  | nil => simp
  | @cons p q r k n e s tail ih =>
    obtain ⟨le,stop,nextInv⟩ := step_invariant s
    by_cases h : k = 0
    · subst k
      exact ⟨by omega,by omega,fun g => by obtain ⟨_,_⟩ := ih.2.2 (nextInv (.inl g)); omega⟩
    · obtain ⟨hn,he⟩ := ih.2.2 (nextInv (.inr h))
      exact ⟨by omega,by omega,fun g => (h (stop g)).elim⟩

theorem after_swap {p q r : Mixed} {n e : ℕ}
    (s : MixedStep p q 2) (tail : Run q r n e) : n = 0 ∧ e = 0 :=
  (mixed_bound tail).2.2 ((step_invariant s).2.2 (.inr (by decide)))

/-- Two demand traces. The free demand dominates the sum of both
occupied demands after one switch. -/
structure RR where
  x : ℝ
  y : ℝ
  z : ℝ
  px : 0 < x
  py : 0 < y

def Sealed (p : RR) : Prop := p.x+p.y ≤ p.z

inductive RRStep (p q : RR) : ℕ → Prop
  | stay (x y z : ℝ) (motion : z ≤ x+y)
      (hx : q.x = p.x-x) (hy : q.y = p.y-y) (hz : p.z-z ≤ q.z) : RRStep p q 0
  | left (w : ℝ) (pos : 0 < w) (hx : q.x = p.x-w) (take : p.z ≤ q.x)
      (cap : q.y ≤ w) (hz : p.x ≤ q.z) : RRStep p q 1
  | right (w : ℝ) (pos : 0 < w) (hy : q.y = p.y-w) (take : p.z ≤ q.y)
      (cap : q.x ≤ w) (hz : p.y ≤ q.z) : RRStep p q 1

inductive RRRun : RR → RR → ℕ → Prop
  | nil (p : RR) : RRRun p p 0
  | cons {p q r k n} (s : RRStep p q k) (tail : RRRun q r n) : RRRun p r (k+n)

theorem two_demands {p q : RR} {n : ℕ} (run : RRRun p q n) :
    n ≤ 1 ∧ (Sealed p → n = 0) := by
  induction run with
  | nil => simp
  | @cons p q r k n s tail ih =>
    cases s with
    | stay x y z motion hx hy hz =>
      have prop : Sealed p → Sealed q := by unfold Sealed; intro; linarith
      exact ⟨by omega,fun h => by have := ih.2 (prop h); omega⟩
    | left w pos hx take cap hz =>
      have g : Sealed q := by unfold Sealed; linarith
      have ng : ¬Sealed p := by unfold Sealed; intro; linarith [p.py]
      simp [ih.2 g,ng]
    | right w pos hy take cap hz =>
      have g : Sealed q := by unfold Sealed; linarith
      have ng : ¬Sealed p := by unfold Sealed; intro; linarith [p.px]
      simp [ih.2 g,ng]

/-- Simultaneous opposite switches of equal sign are impossible.
Use signed coordinates D or -R. -/
theorem same_sign {x y w : ℝ} (pos : 0 < w) :
    ¬ (x+w ≤ y ∧ y+w ≤ x) := by rintro ⟨a,b⟩; linarith

/-- The old bound really does fail, even with strict updates. -/
theorem counterexample :
    min (16:ℝ) (10+5) = 15 ∧ max (2:ℝ) (12-5) = 7 ∧
    (10:ℝ)+5 < 16 ∧ (2:ℝ) < 12-5 := by norm_num

end Gilbert.SwapBound
#print axioms Gilbert.SwapBound.mixed_bound
#print axioms Gilbert.SwapBound.after_swap
#print axioms Gilbert.SwapBound.two_demands
