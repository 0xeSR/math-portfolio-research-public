import JointThreshold

/-! Latest-origin ties at a cut. Each recurrence checks every attaining
predecessor. Distances born on the third slot are late at the cut.
Demands exclude new marks but may still have an exceptional residual. -/
namespace Gilbert.JointStrict
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement Gilbert.JointRun

variable {K h : ℝ} {p q P Q : State} {op : Action} {e : Slot}
  {good : Slot → Prop}

def cleanD {K : ℝ} (p P : State) (good : Slot → Prop) (i : Slot) : Action → Prop
  | .upper c v => (P.d i = p.d i → good i) ∧
      (if i = c then P.d i ≠ v else P.d i = p.d (other i c)+v → good (other i c))
  | .keep c _ => good i ∧ (i ≠ c → P.d i ≠ K)
  | .remove c _ => i = c ∧ good i
  | _ => good i

def cleanR (p P : State) (good : Slot → Prop) (i : Slot) : Action → Prop
  | .upper c v => (P.r i = p.r i → good i) ∧
      (i ≠ c → P.r i = p.r (other i c)-v → good (other i c))
  | .lower c v => good i ∧ P.r i ≠ (if i = c then v else v - p.d (other i c))
  | .keep c v => good i ∧ (i ≠ c → P.r i ≠ v-p.d i)
  | .remove c _ => i = c ∧ good i
  | .skip => good i

def Strict (e i : Slot) (h x y : ℝ) := y < x ∨ y ≤ 0 ∨ (i = e ∧ y ≤ h)

lemma near {u x y : ℝ} (b : u ≤ x) (t : x ≤ y) (s : u = x → x < y) :
    u < y := by
  rcases b.eq_or_lt with z|z
  · exact z.trans_lt (s z)
  · exact z.trans_le t

lemma dist (rel : Rel e h p q) (a : Equations K p P op) (b : Equations K q Q op)
    (ih : ∀ i, good i → p.d i < q.d i) (i : Slot) (g : cleanD (K:=K) p P good i op) :
    P.d i < Q.d i := by
  cases op with
  | upper c v =>
    have a1 := (a.2 i).1
    rw [(b.2 i).1]
    obtain ⟨m,l⟩ := g
    by_cases u : i = c
    · rw [if_pos u] at a1 l ⊢
      apply lt_min
      · exact near (a1.trans_le (min_le_left _ _)) (rel.dist i)
          (fun t => ih i (m t))
      · exact lt_of_le_of_ne (a1.trans_le (min_le_right _ _)) l
    · rw [if_neg u] at a1 l ⊢
      apply lt_min
      · exact near (a1.trans_le (min_le_left _ _)) (rel.dist i)
          (fun t => ih i (m t))
      · exact near (a1.trans_le (min_le_right _ _))
          (add_le_add_right (rel.dist _) _) (fun t => add_lt_add_right (ih _ (l t)) _)
  | keep c v =>
    obtain ⟨m,l⟩ := g
    have a1 := (a.2 i).1
    rw [(b.2 i).1]
    by_cases u : i = c
    · rw [if_pos u] at a1 ⊢; exact a1.trans_lt (ih i m)
    · rw [if_neg u] at a1 ⊢
      exact lt_min (lt_of_le_of_ne (a1.trans_le (min_le_left _ _)) (l u))
        ((a1.trans_le (min_le_right _ _)).trans_lt (add_lt_add_right (ih i m) _))
  | remove c v =>
    rw [(a i).1,(b i).1,if_pos g.1,if_pos g.1]
    exact ih i g.2
  | lower c v => rw [(a i).1,(b i).1]; exact ih i g
  | skip =>
    change P = p at a; change Q = q at b
    rw [a,b]; exact ih i g

lemma still {i : Slot} {x : ℝ} (l : p.r i ≤ x) (m : x = p.r i → good i)
    (rel : Rel e h p q) (ih : ∀ j, good j → Strict e j h (p.r j) (q.r j)) :
    Strict e i h x (q.r i) := by
  rcases l.eq_or_lt with z|z
  · rw [←z]; exact ih i (m z.symm)
  by_cases u : i=e
  · subst i
    rcases le_max_iff.mp rel.extra with a|a
    · exact .inl (a.trans_lt z)
    · exact .inr (.inr ⟨rfl,a⟩)
  · exact .inl ((rel.rest i u).trans_lt z)

lemma upper {i : Slot} {x y z : ℝ} (a : Strict e i h x y) (b : z < x ∨ z ≤ 0) :
    Strict e i h x (max y z) := by
  rcases max_choice y z with l|l
  · rwa [l]
  rw [l]
  exact b.imp_right Or.inl

lemma demand (rel : Rel e h p q) (safe : Safe h op)
    (a : Equations K p P op) (b : Equations K q Q op)
    (ih : ∀ i, good i → Strict e i h (p.r i) (q.r i))
    (i : Slot) (g : cleanR p P good i op) :
    Strict e i (advance e h op) (P.r i) (Q.r i) := by
  cases op with
  | upper c v =>
    obtain ⟨m,l⟩ := g
    have aa := (a.2 i).2
    rw [(b.2 i).2]
    by_cases u : i = c
    · rw [if_pos u] at aa ⊢
      exact still aa.ge m rel ih
    rw [if_neg u] at aa ⊢
    apply upper (still ((le_max_left _ _).trans aa.ge) m rel ih)
    let j := other i c
    have bound : p.r j - v ≤ P.r i := (le_max_right _ _).trans aa.ge
    have hv : 0 < v := a.1
    have sh : h ≤ v := safe
    rcases bound.eq_or_lt with k|k
    · rcases ih j (l u k.symm) with x|x|⟨_,x⟩
      · left; change q.r j - v < _; linarith
      · right; change q.r j - v ≤ _; linarith
      · right; exact sub_nonpos.mpr (x.trans sh)
    · rcases le_max_iff.mp (all_slots rel j) with y|y
      · left; change q.r j - v < _; linarith
      · right; exact sub_nonpos.mpr (y.trans sh)
  | lower c v =>
    obtain ⟨m,l⟩ := g
    have aa := (a i).2
    rw [(b i).2]
    by_cases u : i = c
    · rw [if_pos u] at aa l ⊢
      exact upper (still ((le_max_left _ _).trans aa.ge) (fun _ => m) rel ih)
        (Or.inl (lt_of_le_of_ne ((le_max_right _ _).trans aa.ge) (Ne.symm l)))
    rw [if_neg u] at aa l ⊢
    apply upper (still ((le_max_left _ _).trans aa.ge) (fun _ => m) rel ih)
    exact .inl ((sub_le_sub_left (rel.dist _) _).trans_lt
      (lt_of_le_of_ne ((le_max_right _ _).trans aa.ge) (Ne.symm l)))
  | keep c v =>
    obtain ⟨m,l⟩ := g
    have aa := (a.2 i).2
    rw [(b.2 i).2]
    simp only [advance]
    by_cases u : i = c
    · rw [if_pos u] at aa ⊢
      rw [aa]
      rcases ih i m with k|k|⟨z,k⟩
      · exact .inl k
      · exact .inr (.inl k)
      · rw [if_pos (z.symm.trans u)]; exact .inr (.inr ⟨z,k⟩)
    rw [if_neg u] at aa ⊢
    have hv : 0 < v := a.1
    have ab : p.r i - v ≤ P.r i := (le_max_left _ _).trans ((le_max_right _ _).trans aa.ge)
    have ac : v-p.d i < P.r i := lt_of_le_of_ne
      ((le_max_right _ _).trans ((le_max_right _ _).trans aa.ge)) (Ne.symm (l u))
    rw [max_comm (0:ℝ) (max (q.r i - v) (v - q.d i))]
    apply upper _ (Or.inr le_rfl)
    apply upper _ (Or.inl ((sub_le_sub_left (rel.dist _) _).trans_lt ac))
    rcases ih i m with k|k|⟨z,k⟩
    · left; linarith
    · right; left; linarith
    · rw [if_neg (show e ≠ c from z ▸ u)]
      exact .inr (.inr ⟨z,(show q.r i-v ≤ h-v by linarith).trans (le_max_right _ _)⟩)
  | remove c v =>
    rw [(a i).2,(b i).2,if_pos g.1,if_pos g.1]
    rcases ih i g.2 with k|k|⟨z,k⟩
    · exact .inl k
    · exact .inr (.inl k)
    · simp only [advance, if_pos (z.symm.trans g.1)]; exact .inr (.inr ⟨z,k⟩)
  | skip =>
    change P = p at a; change Q = q at b
    rw [a,b]; exact ih i g

end Gilbert.JointStrict
#print axioms Gilbert.JointStrict.dist
#print axioms Gilbert.JointStrict.demand
