import TraceLink
import Boundary

/-! Lemma 2. A replacement can carry excess demand on one slot until
expiry. The cap condition is checked against the remaining allowance.
No pathwidth assumption is needed for this calculation. -/
namespace Gilbert.Replacement
open Gilbert.TraceCaps Gilbert.TraceLink

def Pass (p : State) : Action → Prop
  | .upper c v => p.r c ≤ v
  | .lower c v => v ≤ p.d c
  | _ => True

def Safe (h : ℝ) : Action → Prop
  | .upper _ v => h ≤ v
  | _ => True

def advance (e : Fin 3) (h : ℝ) : Action → ℝ
  | .keep c w => if e = c then h else max 0 (h-w)
  | .remove c _ => if e = c then h else 0
  | _ => h

structure Rel (e : Fin 3) (h : ℝ) (p q : State) : Prop where
  dist : ∀ i, p.d i ≤ q.d i
  rest : ∀ i, i ≠ e → q.r i ≤ p.r i
  extra : q.r e ≤ max (p.r e) h

variable {e : Fin 3} {K h : ℝ} {p q P Q : State} {op : Action}

lemma all_slots (r : Rel e h p q) (i : Fin 3) : q.r i ≤ max (p.r i) h := by
  by_cases eq : i=e
  · exact eq.symm ▸ r.extra
  · exact (r.rest i eq).trans (le_max_left _ _)

theorem pass_step (r : Rel e h p q) (s : Safe h op) (a : Pass p op) : Pass q op := by
  cases op with
  | upper c v => exact (all_slots r c).trans (max_le a s)
  | lower c v => exact le_trans a (r.dist c)
  | keep | remove | skip => trivial

lemma shifted {x y a b c d w t : ℝ}
    (dx : x ≤ y) (r : b ≤ max a t)
    (e1 : c = max 0 (max (a-w) (w-x))) (e2 : d = max 0 (max (b-w) (w-y))) :
    d ≤ max c (max 0 (t-w)) := by
  rw [e1,e2]
  apply max_le
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  apply max_le
  · rcases le_max_iff.mp r with l|l
    · exact (show b-w ≤ a-w by linarith).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    · exact (show b-w ≤ t-w by linarith).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (show w-y ≤ w-x by linarith).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))

theorem step (r : Rel e h p q) (s : Safe h op)
    (a : Equations K p P op) (b : Equations K q Q op) (nonneg : ∀ i, 0 ≤ P.r i) :
    Rel e (advance e h op) P Q := by
  cases op with
  | skip =>
    change P = p at a
    change Q = q at b
    subst P; subst Q; exact r
  | upper c w =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    change h ≤ w at s
    have aux : ∀ i, Q.r i ≤ max (q.r i) (P.r i) := by
      intro i
      rw [(b i).2]
      by_cases t : i=c
      · rw [if_pos t]; exact le_max_left _ _
      rw [if_neg t]
      apply max_le (le_max_left _ _)
      rcases le_max_iff.mp (all_slots r (other i c)) with l|l
      · have m := (a i).2
        rw [if_neg t] at m
        have h1 : p.r (other i c) - w ≤ P.r i := m.symm ▸ le_max_right _ _
        exact (show q.r (other i c) - w ≤ P.r i by linarith).trans (le_max_right _ _)
      · exact (show q.r (other i c) - w ≤ 0 by linarith).trans ((nonneg i).trans (le_max_right _ _))
    have inc : ∀ i, p.r i ≤ P.r i := by
      intro i
      rw [(a i).2]
      split
      · exact le_rfl
      · exact le_max_left _ _
    refine ⟨?_,fun i ne => (aux i).trans (max_le ((r.rest i ne).trans (inc i)) le_rfl),?_⟩
    · intro i
      rw [(a i).1,(b i).1]
      split
      · exact min_le_min (r.dist _) le_rfl
      · exact min_le_min (r.dist _) (add_le_add_right (r.dist _) _)
    · exact (aux e).trans (max_le (r.extra.trans (max_le_max (inc e) le_rfl)) (le_max_left _ _))
  | lower c w =>
    have aux : ∀ i, Q.r i ≤ max (q.r i) (P.r i) := by
      intro i
      rw [(b i).2,(a i).2]
      split
      · exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
      · have l := r.dist (other i c)
        exact max_le (le_max_left _ _) ((show w-q.d (other i c) ≤ w-p.d (other i c) by linarith).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
    have inc : ∀ i, p.r i ≤ P.r i := by
      intro i
      rw [(a i).2]
      split <;> exact le_max_left _ _
    refine ⟨?_,fun i ne => (aux i).trans (max_le ((r.rest i ne).trans (inc i)) le_rfl),?_⟩
    · intro i; rw [(a i).1,(b i).1]; exact r.dist _
    · exact (aux e).trans (max_le (r.extra.trans (max_le_max (inc e) le_rfl)) (le_max_left _ _))
  | keep c w =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    constructor
    · intro i
      rw [(a i).1,(b i).1]
      split
      · exact r.dist _
      · exact min_le_min le_rfl (add_le_add_right (r.dist _) _)
    · intro i ne
      rw [(a i).2,(b i).2]
      split
      · exact r.rest _ ne
      · have l := r.rest _ ne
        have d := r.dist i
        exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))
    · have x := (a e).2
      have y := (b e).2
      by_cases l : e=c
      · rw [advance,if_pos l,y,x,if_pos l,if_pos l]; exact r.extra
      · rw [if_neg l] at x y
        rw [advance,if_neg l]
        exact shifted (r.dist e) r.extra x y
  | remove c w =>
    have aux : ∀ i, i ≠ c → Q.r i ≤ P.r i := by
      intro i l
      rw [(a i).2,(b i).2,if_neg l,if_neg l]
      have d := r.dist i
      exact max_le_max le_rfl (by linarith)
    constructor
    · intro i
      rw [(a i).1,(b i).1]
      split
      · exact r.dist _
      · exact le_rfl
    · intro i ne
      by_cases l : i=c
      · rw [(a i).2,(b i).2,if_pos l,if_pos l]; exact r.rest _ ne
      · exact aux _ l
    · by_cases l : e=c
      · rw [advance,if_pos l,(a e).2,(b e).2,if_pos l,if_pos l]; exact r.extra
      · exact (aux e l).trans (le_max_left _ _)

end Gilbert.Replacement
#print axioms Gilbert.Replacement.pass_step
#print axioms Gilbert.Replacement.step
