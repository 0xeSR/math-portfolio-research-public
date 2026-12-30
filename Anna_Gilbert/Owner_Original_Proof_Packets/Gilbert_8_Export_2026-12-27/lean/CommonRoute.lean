import Mathlib

/-! Unmarked ordinary arcs in two layers of a shortest-path recurrence.
Labels incorporate the latest-mark and latest-birth priorities. A final
tie is broken by the smallest predecessor slot in both layers. -/
namespace Gilbert.CommonRoute

abbrev Slot := Fin 3
abbrev Label := ℕ → Slot → ℤ
abbrev Arcs := ℕ → Slot → Slot → Prop
abbrev Costs := ℕ → Slot → Slot → ℤ

/-- Other competitors, including births and marks, are allowed. Only
the inequalities against the shared ordinary arcs are required. -/
def Valid (n : ℕ) (a : Arcs) (w : Costs) (f : Label) : Prop :=
  ∀ t, t < n → ∀ i j, a t i j → f (t+1) j ≤ f t i + w t i j

structure Route (n : ℕ) (a : Arcs) (w : Costs) (f : Label) (p : ℕ → Slot) : Prop where
  arc : ∀ t, t < n → a t (p t) (p (t+1))
  tight : ∀ t, t < n → f (t+1) (p (t+1)) = f t (p t) + w t (p t) (p (t+1))
  prefer : ∀ t, t < n → ∀ i, a t i (p (t+1)) →
    f (t+1) (p (t+1)) = f t i + w t i (p (t+1)) → p t ≤ i

variable {n : ℕ} {a : Arcs} {w : Costs} {f g : Label} {p q : ℕ → Slot}

lemma along (h : Route n a w f p) (valid : Valid n a w g)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    g j (p j) - f j (p j) ≤ g i (p i) - f i (p i) := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj : j < n := jn
    have h1 := valid j hj _ _ (h.arc j hj)
    have h2 := h.tight j hj
    have := ih hj.le
    omega

/-- Equality of the gaps at the two ends forces every intervening
ordinary arc of the first trace to attain in the second layer too. -/
lemma transfer (h : Route n a w f p) (valid : Valid n a w g)
    (eq : g 0 (p 0) - f 0 (p 0) = g n (p n) - f n (p n)) (t : ℕ) (ht : t < n) :
    g (t+1) (p (t+1)) = g t (p t) + w t (p t) (p (t+1)) := by
  have left := along h valid (Nat.zero_le t) ht.le
  have right := along h valid (show t+1 ≤ n from ht) le_rfl
  have h1 := h.tight t ht
  have h2 := valid t ht _ _ (h.arc t ht)
  omega

theorem common_route (vf : Valid n a w f) (vg : Valid n a w g)
    (hp : Route n a w f p) (hq : Route n a w g q)
    (start : p 0 = q 0) (last : p n = q n) :
    ∀ t, t ≤ n → p t = q t := by
  have pbound := along hp vg (Nat.zero_le n) le_rfl
  have qbound := along hq vf (Nat.zero_le n) le_rfl
  rw [← start,← last] at qbound
  have peq : g 0 (p 0) - f 0 (p 0) = g n (p n) - f n (p n) := by omega
  have qeq : f 0 (q 0) - g 0 (q 0) = f n (q n) - g n (q n) := by
    rw [← start,← last]; omega
  have back : ∀ t, t < n → p (t+1) = q (t+1) → p t = q t := by
    intro t ht e
    have u := transfer hp vg peq t ht
    have v := transfer hq vf qeq t ht
    have pa := hp.arc t ht
    have qa := hq.arc t ht
    rw [e] at u pa
    rw [← e] at v qa
    exact le_antisymm (hp.prefer t ht _ qa v) (hq.prefer t ht _ pa u)
  have rev : ∀ k, k ≤ n → p (n-k) = q (n-k) := by
    intro k
    induction k with
    | zero => intro _; simpa using last
    | succ k ih =>
      intro hk
      apply back _ (by omega)
      rw [show n-(k+1)+1 = n-k by omega]
      exact ih (by omega)
  intro t ht
  simpa [Nat.sub_sub_self ht] using rev (n-t) (by omega)

/-- Encode the lexicographic priorities by one integer. Smaller penalties
stand for more recent times. The base exceeds every individual penalty. -/
def key (b cost mark birth : ℤ) := (cost*b + mark)*b + birth

theorem key_lt {b x y m n u v : ℤ} (hb : 0 < b)
    (hm : 0 ≤ m) (hm' : m < b) (hn : 0 ≤ n) (hn' : n < b)
    (hu : 0 ≤ u) (hu' : u < b) (hv : 0 ≤ v) (hv' : v < b) :
    key b x m u < key b y n v ↔ x < y ∨ (x = y ∧ (m < n ∨ (m = n ∧ u < v))) := by
  have digit : ∀ a c i j : ℤ, 0 ≤ i → i < b → 0 ≤ j → j < b →
      (a*b+i < c*b+j ↔ a < c ∨ (a = c ∧ i < j)) := by
    intro a c i j i0 ib j0 jb
    rcases lt_trichotomy a c with h|h|h
    · have := mul_le_mul_of_nonneg_right (show a+1 ≤ c by omega) hb.le
      rw [add_mul,one_mul] at this
      omega
    · subst c; omega
    · have := mul_le_mul_of_nonneg_right (show c+1 ≤ a by omega) hb.le
      rw [add_mul,one_mul] at this
      omega
  have q := digit x y m n hm hm' hn hn'
  have r := digit y x n m hn hn' hm hm'
  unfold key
  rw [digit _ _ u v hu hu' hv hv']
  omega

theorem ordinary_increment (b x m u l : ℤ) :
    key b (x+l) m u = key b x m u + l*b*b := by unfold key; ring

end Gilbert.CommonRoute
#print axioms Gilbert.CommonRoute.common_route
#print axioms Gilbert.CommonRoute.key_lt
