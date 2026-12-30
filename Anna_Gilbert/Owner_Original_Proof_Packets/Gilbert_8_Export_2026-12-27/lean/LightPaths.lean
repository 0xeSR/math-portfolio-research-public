import SupportWalk

/-! Q1. The bivalued test on an actual finite simple graph. -/
namespace Gilbert.LightPaths
open SimpleGraph Gilbert.SupportWalk Gilbert.Cut
variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {S : Finset (Sym2 V)}
  {a b : ℝ} {x y : V}

lemma light_sum (p : G.Walk x y) (h : ∀ e ∈ p.edges, w e = a) :
    walkWeight w p = p.length * a := by
  induction p with
  | nil => simp [walkWeight]
  | @cons i j k e p ih =>
    simp only [Walk.edges_cons,List.forall_mem_cons] at h
    have eq := ih h.2
    simp only [walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons,Walk.length_cons,
      h.1,Nat.cast_add,Nat.cast_one] at *
    linarith

lemma dichotomy (ha : 0 < a) (ab : a < b) (wts : ∀ e, w e = a ∨ w e = b)
    (p : G.Walk x y) : b ≤ walkWeight w p ∨ ∀ e ∈ p.edges, w e = a := by
  induction p with
  | nil => right; simp
  | @cons x y z e p ih =>
    have pos := MetricBridge.walk_nonneg G w (fun i => by rcases wts i with h|h <;> linarith) p
    simp only [walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons,List.forall_mem_cons] at *
    rcases wts s(x,y) with h|h
    · rcases ih with t|t
      · left; linarith
      · exact Or.inr ⟨h,t⟩
    · left; linarith

theorem light_test [Fintype V] (ha : 0 < a) (ab : a < b) (wts : ∀ e, w e = a ∨ w e = b)
    (L : ℕ) (lo : L*a < b) (hi : b ≤ ((L:ℝ)+1)*a) (io : Bool) :
    On G w S io ↔ ∀ x y, G.Adj x y → (io = true ∨ s(x,y) ∉ S) → w s(x,y) = b →
      ∀ p : (G.deleteEdges ↑S).Walk x y, (∀ e ∈ p.edges, w e = a) → L < p.length := by
  have hw : ∀ e, a ≤ w e := fun e => by rcases wts e with h|h <;> linarith
  rw [criterion ha hw]
  constructor
  · intro ok x y e keep heavy p light
    have r := ok x y e keep p
    rw [heavy,light_sum p light] at r
    by_contra! h
    exact lo.not_ge (r.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ha.le))
  · intro test x y e keep p
    rcases dichotomy ha ab wts p with h|h
    · exact le_trans (show w s(x,y) ≤ b by rcases wts s(x,y) with k|k <;> linarith) h
    rw [light_sum p h]
    rcases wts s(x,y) with l|l
    · have p1 : 1 ≤ p.length := by
        cases p with
        | nil => exact (e.ne rfl).elim
        | cons => simp
      rw [l]
      exact le_mul_of_one_le_left ha.le (by exact_mod_cast p1)
    · have le : L+1 ≤ p.length := test x y e keep l p h
      rw [l]
      exact hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) ha.le)

theorem trivial_repair [Fintype V] (G : SimpleGraph V) (ha : 0 < a) (ab : a < b)
    (wts : ∀ e, w e = a ∨ w e = b) (small : b ≤ 2*a) (io : Bool) :
    On G w ∅ io := by
  rw [light_test ha ab wts 1 (by simpa using ab) (by push_cast; linarith) io]
  intro x y e _ heavy p h
  cases p with
  | nil => exact (e.ne rfl).elim
  | @cons x z y a1 tail =>
    cases tail with
    | nil =>
      have eq := h s(x,y) (by simp)
      linarith
    | cons => simp

end Gilbert.LightPaths
#print axioms Gilbert.LightPaths.light_test
#print axioms Gilbert.LightPaths.trivial_repair
