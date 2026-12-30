import Replacement

/-! A suffix may be replayed while the alternative has excess demand in
one slot. A failed alternative need not supply any successor equations. -/
namespace Gilbert.Suffix
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement

theorem replay (n : ℕ) (e : Fin 3) (K : ℝ) (p q : ℕ → State)
    (a : ℕ → Action) (h : ℕ → ℝ)
    (init : Rel e (h 0) (p 0) (q 0))
    (ok : ∀ t, t < n → Pass (p t) (a t))
    (eq : ∀ t, t < n → Equations K (p t) (p (t+1)) (a t))
    (alt : ∀ t, t < n → Pass (q t) (a t) → Equations K (q t) (q (t+1)) (a t))
    (nn : ∀ t, t ≤ n → ∀ i, 0 ≤ (p t).r i)
    (safe : ∀ t, t < n → Safe (h t) (a t))
    (adv : ∀ t, t < n → h (t+1) = advance e (h t) (a t))
    (expired : h n = 0) :
    (∀ t, t < n → Pass (q t) (a t)) ∧
    (∀ i, (p n).d i ≤ (q n).d i) ∧ (∀ i, (q n).r i ≤ (p n).r i) := by
  have inv : ∀ t, t ≤ n → Rel e (h t) (p t) (q t) := by
    intro t
    induction t with
    | zero => exact fun _ => init
    | succ t ih =>
      intro ht
      have r := ih (by omega)
      have f := pass_step r (safe t ht) (ok t ht)
      rw [adv t ht]
      exact step r (safe t ht) (eq t ht) (alt t ht f) (nn _ ht)
  refine ⟨fun t l => pass_step (inv t l.le) (safe t l) (ok t l), (inv n le_rfl).dist,?_⟩
  intro i
  have out := all_slots (inv n le_rfl) i
  rwa [expired,max_eq_left (nn n le_rfl i)] at out

/-- Propagation of a single original demand term, separately from any
competing terms. Nonpositive terms stay nonpositive. -/
def Limited (e : Fin 3) (h : ℝ) (i : Fin 3) (r : ℝ) : Prop :=
  r ≤ 0 ∨ (i = e ∧ r ≤ h)

inductive Ordinary : Action → Fin 3 → Fin 3 → ℝ → ℝ → Prop
  | same (i : Fin 3) (r : ℝ) (op : Action)
      (allowed : ∀ c w, op = .remove c w → i = c) :
      Ordinary op i i r (r - shift op i)
  | cross (i j c : Fin 3) (r w : ℝ) (pos : 0 < w) :
      Ordinary (.upper c w) i j r (r-w)

theorem residual_step {e i j : Fin 3} {r s h : ℝ} {a : Action}
    (t : Ordinary a i j r s) (l : Limited e h i r) (safe : Safe h a)
    (wt : ∀ c w, a = .keep c w → 0 < w) :
    Limited e (advance e h a) j s := by
  cases t with
  | cross i j c r w pos =>
    change h ≤ w at safe
    left
    rcases l with l|⟨_,l⟩ <;> linarith
  | same i r op allow =>
    cases a with
    | keep c w =>
      have pos := wt c w rfl
      rcases l with l|⟨u,l⟩
      · left; simp only [shift]; split <;> linarith
      · subst i
        right
        refine ⟨rfl,?_⟩
        simp only [advance,shift]
        split
        · simpa using l
        · exact (show r-w ≤ h-w by linarith).trans (le_max_right _ _)
    | remove c w =>
      have u := allow c w rfl
      rcases l with l|⟨v,l⟩
      · left; simpa [shift] using l
      · right
        have ec : e = c := v.symm.trans u
        exact ⟨v,by simpa [shift,advance,ec] using l⟩
    | upper | lower | skip => simpa [shift,advance] using l

theorem residual_expires (n : ℕ) (e : Fin 3) (a : ℕ → Action) (h : ℕ → ℝ)
    (i : ℕ → Fin 3) (r : ℕ → ℝ)
    (start : i 0 = e) (first : r 0 ≤ h 0)
    (run : ∀ t, t < n → Ordinary (a t) (i t) (i (t+1)) (r t) (r (t+1)))
    (wt : ∀ t, t < n → ∀ c w, a t = .keep c w → 0 < w)
    (safe : ∀ t, t < n → Safe (h t) (a t))
    (adv : ∀ t, t < n → h (t+1) = advance e (h t) (a t))
    (expired : h n = 0) : r n ≤ 0 := by
  have inv : ∀ t, t ≤ n → Limited e (h t) (i t) (r t) := by
    intro t
    induction t with
    | zero => exact fun _ => .inr ⟨start, first⟩
    | succ t ih =>
      intro l
      rw [adv t l]
      exact residual_step (run t l) (ih (by omega)) (safe t l) (wt t l)
  rcases inv n le_rfl with l|⟨_,l⟩
  · exact l
  · rwa [expired] at l

/-- A possibly worsened term is harmless if it is still strictly above
the old minimum. Apply to signed demands with a negative old minimum. -/
theorem strict_after_expiry {I : Type*} (f g : I → ℝ) (a b : ℝ)
    (old : ∀ i, a ≤ f i) (new : ∃ i, g i = b)
    (compare : ∀ i, (f i ≤ g i ∧ (f i = a → f i < g i)) ∨ a < g i) : a < b := by
  obtain ⟨i,rfl⟩ := new
  rcases compare i with ⟨le,lt⟩|l
  · rcases (old i).eq_or_lt with eq|l
    · exact eq.trans_lt (lt eq.symm)
    · exact l.trans_le le
  · exact l

end Gilbert.Suffix
#print axioms Gilbert.Suffix.replay
#print axioms Gilbert.Suffix.residual_expires
#print axioms Gilbert.Suffix.strict_after_expiry
