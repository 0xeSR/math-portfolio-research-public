import Mathlib
open Finset

/-! Q3, outerplanar case: the profile algebra of the series-parallel dynamic program on the canonical
decomposition of an outerplanar graph (every parallel node is a chord in parallel with a series part).
A profile is `(d, r)`: `d = none` means `∞` (terminals disconnected), `r = none` means `−∞` (no demand). -/
namespace Gilbert.Outer

/-- Canonical decomposition trees of outerplanar graphs. -/
inductive OT
  | leaf (w : ℝ)
  | ser (a b : OT)
  | par (w : ℝ) (k : OT)   -- a chord of weight `w` in parallel with `k`

noncomputable def OT.weights : OT → Finset ℝ
  | .leaf w => {w}
  | .ser a b => a.weights ∪ b.weights
  | .par w k => insert w k.weights

/-- `Option ℝ` as `ℝ ∪ {−∞}` (for demands). -/
noncomputable def omax : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

/-- `r − d` with `r ∈ ℝ ∪ {−∞}`, `d ∈ ℝ ∪ {∞}`; the result is `−∞` if either is infinite. -/
noncomputable def osub : Option ℝ → Option ℝ → Option ℝ
  | some r, some d => some (r - d)
  | _, _ => none

noncomputable def oadd : Option ℝ → Option ℝ → Option ℝ
  | some x, some y => some (x + y)
  | _, _ => none

/-- `x ≥ w` for `x ∈ ℝ ∪ {∞}`. -/
def geW : Option ℝ → ℝ → Prop
  | none, _ => True
  | some x, w => w ≤ x

/-- `x ≤ w` for `x ∈ ℝ ∪ {−∞}`. -/
def leW : Option ℝ → ℝ → Prop
  | none, _ => True
  | some x, w => x ≤ w

structure Prof where
  c : ℕ
  d : Option ℝ
  r : Option ℝ

/-- Series composition. -/
noncomputable def serOp (p q : Prof) : Prof :=
  ⟨p.c + q.c, oadd p.d q.d, omax (osub p.r q.d) (osub q.r p.d)⟩

/-- Achievable profiles for metric repair (`io = false`) and increase-only repair (`io = true`). -/
inductive Ach (io : Bool) : OT → Prof → Prop
  | keep (w : ℝ) : Ach io (.leaf w) ⟨0, some w, some w⟩
  | del (w : ℝ) : Ach io (.leaf w) ⟨1, none, if io then some w else none⟩
  | ser {a b : OT} {p q : Prof} : Ach io a p → Ach io b q → Ach io (.ser a b) (serOp p q)
  | parKeep {w : ℝ} {k : OT} {p : Prof} : Ach io k p → geW p.d w → leW p.r w →
      Ach io (.par w k) ⟨p.c, some w, some w⟩
  | parDel {w : ℝ} {k : OT} {p : Prof} : Ach io k p → (io → geW p.d w) →
      Ach io (.par w k) ⟨p.c + 1, p.d, if io then omax (some w) p.r else p.r⟩

/-- **Key lemma (MR).** Every achievable profile with finite `d` has finite `r`, and `r + d` is twice the
weight of some edge. -/
theorem R_twice (T : OT) (p : Prof) (h : Ach false T p) (d : ℝ) (hd : p.d = some d) :
    ∃ r, p.r = some r ∧ ∃ w ∈ T.weights, r + d = 2 * w := by
  induction h generalizing d with
  | keep w => simp at hd; subst hd; exact ⟨w, rfl, w, by simp [OT.weights], by ring⟩
  | del w => simp at hd
  | @ser a b p q ha hb iha ihb =>
    simp only [serOp] at hd
    cases hp : p.d with
    | none => simp [hp, oadd] at hd
    | some x =>
      cases hq : q.d with
      | none => simp [hp, hq, oadd] at hd
      | some y =>
        simp only [hp, hq, oadd, Option.some.injEq] at hd
        obtain ⟨a', ha', w1, hw1, e1⟩ := iha x hp
        obtain ⟨b', hb', w2, hw2, e2⟩ := ihb y hq
        refine ⟨max (a' - y) (b' - x), by simp [serOp, hp, hq, ha', hb', osub, omax], ?_⟩
        rcases le_total (a' - y) (b' - x) with h | h
        · exact ⟨w2, by simp [OT.weights, hw2], by rw [max_eq_right h]; linarith⟩
        · exact ⟨w1, by simp [OT.weights, hw1], by rw [max_eq_left h]; linarith⟩
  | @parKeep w k p hk _ _ _ =>
    simp at hd; subst hd; exact ⟨w, rfl, w, by simp [OT.weights], by ring⟩
  | @parDel w k p hk _ ih =>
    obtain ⟨r, hr, w', hw', e⟩ := ih d hd
    exact ⟨r, by simpa using hr, w', by simp [OT.weights, hw'], e⟩

/-- `q` dominates `p`: at least the distance, at most the demand. -/
def Dom (q p : Prof) : Prop :=
  (match p.d, q.d with
    | _, none => True
    | none, some _ => False
    | some x, some y => x ≤ y) ∧
  (match q.r, p.r with
    | none, _ => True
    | some _, none => False
    | some x, some y => x ≤ y)

/-- **Frontier bound (MR).** A family of achievable profiles in which no member dominates another
(in particular, the profiles the dynamic program keeps for one cost) has at most `#weights + 1` members. -/
theorem antichain_card (T : OT) (A : Finset Prof) (hA : ∀ p ∈ A, Ach false T p)
    (hanti : ∀ p ∈ A, ∀ q ∈ A, Dom q p → q = p) : A.card ≤ T.weights.card + 1 := by
  classical
  set Afin := A.filter fun p => p.d.isSome
  set Ainf := A.filter fun p => p.d = none
  have hsplit : A.card = Afin.card + Ainf.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext p; simp only [Afin, Ainf, mem_union, mem_filter]
      cases p.d <;> simp
    · exact disjoint_filter.mpr fun p _ h1 h2 => by simp [h2] at h1
  -- at most one profile with infinite distance
  have hinf : Ainf.card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    simp only [Ainf, mem_filter] at hp hq
    have key : Dom q p ∨ Dom p q := by
      unfold Dom; rw [hp.2, hq.2]
      cases hpr : p.r <;> cases hqr : q.r <;> simp
      exact le_total _ _ |>.symm
    rcases key with h | h
    · exact (hanti p hp.1 q hq.1 h).symm
    · exact hanti q hq.1 p hp.1 h
  -- finite ones inject into the weights via `R = r + d = 2w`
  have hfin : Afin.card ≤ T.weights.card := by
    have hR : ∀ p ∈ Afin, ∃ w ∈ T.weights, ∃ d r, p.d = some d ∧ p.r = some r ∧ r + d = 2 * w := by
      intro p hp
      simp only [Afin, mem_filter, Option.isSome_iff_exists] at hp
      obtain ⟨hpA, d, hd⟩ := hp
      obtain ⟨r, hr, w, hw, e⟩ := R_twice T p (hA p hpA) d hd
      exact ⟨w, hw, d, r, hd, hr, e⟩
    choose f hf d r hd hr he using hR
    refine card_le_card_of_injOn (fun p => if h : p ∈ Afin then f p h else 0) ?_ ?_
    · intro p hp
      have hp' : p ∈ Afin := hp
      show (if h : p ∈ Afin then f p h else 0) ∈ T.weights
      rw [dif_pos hp']; exact hf p hp'
    · intro p hp q hq hpq
      simp only [mem_coe] at hp hq
      simp only [dif_pos hp, dif_pos hq] at hpq
      have e1 := he p hp; have e2 := he q hq
      rw [hpq] at e1
      have hpA : p ∈ A := (mem_filter.mp hp).1
      have hqA : q ∈ A := (mem_filter.mp hq).1
      rcases le_total (d p hp) (d q hq) with h | h
      · refine (hanti p hpA q hqA ⟨?_, ?_⟩).symm
        · simp only [hd p hp, hd q hq]; exact h
        · simp only [hr p hp, hr q hq]; linarith
      · refine hanti q hqA p hpA ⟨?_, ?_⟩
        · simp only [hd p hp, hd q hq]; exact h
        · simp only [hr p hp, hr q hq]; linarith
  omega

end Gilbert.Outer

#print axioms Gilbert.Outer.antichain_card
