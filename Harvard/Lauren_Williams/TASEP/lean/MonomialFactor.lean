import Mathlib

/-!
# The monomial factor theorem of Kim and Williams, combinatorially (their Problem 11.2)

Sites of the ring are the elements of `ZMod n`. A labelled row with `m` balls is a function `p : ℕ → ZMod n`
that is injective on the labels `1, …, m`; `p s` is the site of the ball with label `s`.
All other sites of the row are vacancies.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace MonomialFactor

variable {n : ℕ} [NeZero n]

/-- number of steps up from site `x` to site `y` on the ring -/
def up (x y : ZMod n) : ℕ := (y - x).val

lemma up_lt (x y : ZMod n) : up x y < n := ZMod.val_lt _

@[simp] lemma up_self (x : ZMod n) : up x x = 0 := by simp [up]

lemma up_inj {c x y : ZMod n} (h : up c x = up c y) : x = y := by
  have h1 : x - c = y - c := ZMod.val_injective n h
  exact sub_left_injective h1

/-- distances on the ring in terms of the positions after cutting the ring at `c` -/
lemma up_cut (c x y : ZMod n) :
    up x y = if up c x ≤ up c y then up c y - up c x else up c y + n - up c x := by
  unfold up
  have e : y - x = (y - c) - (x - c) := by ring
  split_ifs with h
  · rw [e, ZMod.val_sub h]
  · push_neg at h
    have e2 : y - x = -((x - c) - (y - c)) := by ring
    have h3 : ((x - c) - (y - c)).val = (x - c).val - (y - c).val := ZMod.val_sub h.le
    have h4 : (x - c) - (y - c) ≠ 0 := by
      intro h0; rw [h0] at h3; simp at h3; omega
    rw [e2, ZMod.neg_val, if_neg h4, h3]
    have := ZMod.val_lt (x - c)
    omega

/-- `α_r`: the number of sites with a letter greater than `r+1` on the way up from the ball `r+1` to the ball `r`
(vacancies count as larger letters) -/
def alpha (p : ℕ → ZMod n) (r : ℕ) : ℕ :=
  #{v : ZMod n | 0 < up (p (r+1)) v ∧ up (p (r+1)) v < up (p (r+1)) (p r) ∧ ∀ j ∈ Icc 1 (r+1), p j ≠ v}

/-- the number of sites below the ball `r`, after cutting at `c`, which have no ball with a label `< r` -/
def rho (c : ZMod n) (p : ℕ → ZMod n) (r : ℕ) : ℕ :=
  #{v : ZMod n | up c v < up c (p r) ∧ ∀ j ∈ Ico 1 r, p j ≠ v}

lemma card_free (p : ℕ → ZMod n) (r : ℕ) (hp : Set.InjOn p (Set.Ico 1 r)) :
    #{v : ZMod n | ∀ j ∈ Ico 1 r, p j ≠ v} + (r - 1) = n := by
  have h1 : ({v : ZMod n | ∀ j ∈ Ico 1 r, p j ≠ v} : Finset (ZMod n)) = univ \ (Ico 1 r).image p := by
    ext v; simp
  have h2 : #((Ico 1 r).image p) = r - 1 := by
    rw [card_image_of_injOn (by simpa using hp)]; simp
  have h3 := card_sdiff_add_card_eq_card (subset_univ ((Ico 1 r).image p))
  rw [card_univ, ZMod.card] at h3
  rw [h1, ← h2]; exact h3

lemma card_int (P : ZMod n → Prop) [h1 : DecidablePred P] [h2 : ∀ v, Decidable (P v)] :
    ((#{v : ZMod n | P v} : ℕ) : ℤ) = ∑ v : ZMod n, @ite ℤ (P v) (h2 v) 1 0 := by
  have : h1 = h2 := Subsingleton.elim _ _
  subst this; rw [card_filter]; push_cast; rfl

/-- the key formula -/
lemma alpha_eq (c : ZMod n) (p : ℕ → ZMod n) (r : ℕ) (hr : 1 ≤ r) (hp : Set.InjOn p (Set.Icc 1 (r+1))) :
    (alpha p r : ℤ) = rho c p r - rho c p (r+1) - 1
      + (if up c (p r) < up c (p (r+1)) then (n : ℤ) - r else 0) := by
  have hne : p r ≠ p (r+1) := fun h => by
    have := hp (Set.mem_Icc.2 ⟨hr, by omega⟩) (Set.mem_Icc.2 ⟨by omega, le_rfl⟩) h; omega
  have hY : ∀ j ∈ Ico 1 r, p j ≠ p r := fun j hj h => by
    rw [mem_Ico] at hj
    have := hp (Set.mem_Icc.2 ⟨hj.1, by omega⟩) (Set.mem_Icc.2 ⟨hr, by omega⟩) h; omega
  have hX : ∀ j ∈ Ico 1 r, p j ≠ p (r+1) := fun j hj h => by
    rw [mem_Ico] at hj
    have := hp (Set.mem_Icc.2 ⟨hj.1, by omega⟩) (Set.mem_Icc.2 ⟨by omega, le_rfl⟩) h; omega
  have s1 : ∀ v, (∀ j ∈ Icc 1 (r+1), p j ≠ v) ↔ (∀ j ∈ Ico 1 r, p j ≠ v) ∧ v ≠ p r ∧ v ≠ p (r+1) := by
    intro v; constructor
    · intro h
      exact ⟨fun j hj => h j (by rw [mem_Ico] at hj; rw [mem_Icc]; omega),
        (h r (by rw [mem_Icc]; omega)).symm, (h (r+1) (by rw [mem_Icc]; omega)).symm⟩
    · rintro ⟨h1, h2, h3⟩ j hj
      rw [mem_Icc] at hj
      rcases Nat.lt_or_ge j r with h | h
      · exact h1 j (mem_Ico.2 ⟨hj.1, h⟩)
      · rcases Nat.eq_or_lt_of_le h with h | h
        · subst h; exact h2.symm
        · have : j = r + 1 := by omega
          subst this; exact h3.symm
  have s2 : ∀ v, (∀ j ∈ Ico 1 (r+1), p j ≠ v) ↔ (∀ j ∈ Ico 1 r, p j ≠ v) ∧ v ≠ p r := by
    intro v; constructor
    · intro h
      exact ⟨fun j hj => h j (by rw [mem_Ico] at hj ⊢; omega), (h r (by rw [mem_Ico]; omega)).symm⟩
    · rintro ⟨h1, h2⟩ j hj
      rw [mem_Ico] at hj
      rcases Nat.lt_or_ge j r with h | h
      · exact h1 j (mem_Ico.2 ⟨hj.1, h⟩)
      · have : j = r := by omega
        subst this; exact h2.symm
  have hXY : up c (p r) ≠ up c (p (r+1)) := fun h => hne (up_inj h)
  have one : ∀ x : ZMod n, (∑ v : ZMod n, if v = x then (1:ℤ) else 0) = 1 := by intro x; simp
  have hfree := card_free p r (hp.mono (fun j hj => by
    rw [Set.mem_Ico] at hj; exact Set.mem_Icc.2 ⟨hj.1, by omega⟩))
  have pt : ∀ v : ZMod n, ∀ x, v = x ↔ up c v = up c x := fun v x => ⟨fun h => by rw [h], fun h => up_inj h⟩
  split_ifs with hlt
  · -- the way up passes the cut
    have key : ∀ v : ZMod n,
        (if (0 < up (p (r+1)) v ∧ up (p (r+1)) v < up (p (r+1)) (p r) ∧ ∀ j ∈ Icc 1 (r+1), p j ≠ v) then (1:ℤ) else 0)
        = (if (up c v < up c (p r) ∧ ∀ j ∈ Ico 1 r, p j ≠ v) then (1:ℤ) else 0)
          - (if (up c v < up c (p (r+1)) ∧ ∀ j ∈ Ico 1 (r+1), p j ≠ v) then (1:ℤ) else 0)
          + (if (∀ j ∈ Ico 1 r, p j ≠ v) then (1:ℤ) else 0)
          - (if v = p r then (1:ℤ) else 0) - (if v = p (r+1) then (1:ℤ) else 0) := by
      intro v
      have b1 := up_lt c v
      have b2 := up_lt c (p r)
      have b3 := up_lt c (p (r+1))
      rw [s1, s2, up_cut c (p (r+1)) v, up_cut c (p (r+1)) (p r)]
      by_cases hv : ∀ j ∈ Ico 1 r, p j ≠ v
      · have t1 : (v ≠ p r) ↔ up c v ≠ up c (p r) := not_congr (pt v (p r))
        have t2 : (v ≠ p (r+1)) ↔ up c v ≠ up c (p (r+1)) := not_congr (pt v (p (r+1)))
        rw [t1, t2]
        simp only [pt v (p r), pt v (p (r+1)), eq_true hv, true_and, and_true, if_true]
        generalize up c v = V at *
        generalize up c (p r) = Y at *
        generalize up c (p (r+1)) = X at *
        by_cases g1 : X ≤ V <;> by_cases g2 : X ≤ Y <;> simp only [g1, g2, if_true, if_false] <;>
          split_ifs <;> first | (exfalso; omega) | norm_num
      · have e1 : v ≠ p r := fun h => hv (by rw [h]; exact hY)
        have e2 : v ≠ p (r+1) := fun h => hv (by rw [h]; exact hX)
        simp only [eq_false hv, false_and, and_false, if_false, if_neg e1, if_neg e2]; norm_num
    have : (alpha p r : ℤ) = rho c p r - rho c p (r+1) + #{v : ZMod n | ∀ j ∈ Ico 1 r, p j ≠ v} - 1 - 1 := by
      unfold alpha rho
      have k2 := sum_congr rfl (fun v (_ : v ∈ (univ : Finset (ZMod n))) => key v)
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, one, one] at k2
      rw [card_int, card_int, card_int, card_int]; exact k2
    omega
  · have hgt : up c (p (r+1)) < up c (p r) := by omega
    have key : ∀ v : ZMod n,
        (if (0 < up (p (r+1)) v ∧ up (p (r+1)) v < up (p (r+1)) (p r) ∧ ∀ j ∈ Icc 1 (r+1), p j ≠ v) then (1:ℤ) else 0)
        = (if (up c v < up c (p r) ∧ ∀ j ∈ Ico 1 r, p j ≠ v) then (1:ℤ) else 0)
          - (if (up c v < up c (p (r+1)) ∧ ∀ j ∈ Ico 1 (r+1), p j ≠ v) then (1:ℤ) else 0)
          - (if v = p (r+1) then (1:ℤ) else 0) := by
      intro v
      have b1 := up_lt c v
      have b2 := up_lt c (p r)
      have b3 := up_lt c (p (r+1))
      rw [s1, s2, up_cut c (p (r+1)) v, up_cut c (p (r+1)) (p r)]
      by_cases hv : ∀ j ∈ Ico 1 r, p j ≠ v
      · have t1 : (v ≠ p r) ↔ up c v ≠ up c (p r) := not_congr (pt v (p r))
        have t2 : (v ≠ p (r+1)) ↔ up c v ≠ up c (p (r+1)) := not_congr (pt v (p (r+1)))
        rw [t1, t2]
        simp only [pt v (p r), pt v (p (r+1)), eq_true hv, true_and, and_true, if_true]
        generalize up c v = V at *
        generalize up c (p r) = Y at *
        generalize up c (p (r+1)) = X at *
        by_cases g1 : X ≤ V <;> by_cases g2 : X ≤ Y <;> simp only [g1, g2, if_true, if_false] <;>
          split_ifs <;> first | (exfalso; omega) | norm_num
      · have e2 : v ≠ p (r+1) := fun h => hv (by rw [h]; exact hX)
        simp only [eq_false hv, false_and, and_false, if_false, if_neg e2]; norm_num
    have : (alpha p r : ℤ) = rho c p r - rho c p (r+1) - 1 := by
      unfold alpha rho
      have k2 := sum_congr rfl (fun v (_ : v ∈ (univ : Finset (ZMod n))) => key v)
      rw [sum_sub_distrib, sum_sub_distrib, one] at k2
      rw [card_int, card_int, card_int]; exact k2
    omega

/-- Row `m+1` (labelled by `b`) arises from row `m` (labelled by `a`) by bully paths: path `s` starts at `a s` and goes down;
`b s` is the first site it meets among the sites `b s, b (s+1), …, b (m+1)` of the balls which have no label yet. -/
def IsStep (m : ℕ) (a b : ℕ → ZMod n) : Prop :=
  ∀ s ∈ Icc 1 m, ∀ j ∈ Icc s (m+1), up (b s) (a s) ≤ up (b j) (a s)

/-- the vacancies of the lower row which path `s` meets (its starting site included) -/
def trav (m : ℕ) (a b : ℕ → ZMod n) (s : ℕ) : Finset (ZMod n) :=
  {v : ZMod n | up v (a s) < up (b s) (a s) ∧ ∀ j ∈ Icc 1 (m+1), b j ≠ v}

/-- after cutting at the new ball `m+1`, all paths go straight down, and they respect the order of the labels -/
lemma step_lin {m : ℕ} {a b : ℕ → ZMod n} (h : IsStep m a b) {s : ℕ} (hs : s ∈ Icc 1 m) :
    up (b (m+1)) (b s) ≤ up (b (m+1)) (a s) ∧
    ∀ j ∈ Icc s (m+1), up (b (m+1)) (b s) < up (b (m+1)) (b j) → up (b (m+1)) (a s) < up (b (m+1)) (b j) := by
  have hs' := mem_Icc.1 hs
  have l1 := up_lt (b (m+1)) (b s)
  have l2 := up_lt (b (m+1)) (a s)
  have h0 := h s hs (m+1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
  rw [up_cut (b (m+1)) (b s) (a s)] at h0
  have h1 : up (b (m+1)) (b s) ≤ up (b (m+1)) (a s) := by
    by_contra hc
    rw [if_neg hc] at h0; omega
  refine ⟨h1, fun j hj hlt => ?_⟩
  have h2 := h s hs j hj
  rw [up_cut (b (m+1)) (b s) (a s), up_cut (b (m+1)) (b j) (a s), if_pos h1] at h2
  by_contra hc
  rw [if_pos (by omega)] at h2; omega

/-- sites at or below `y` with a ball of label `< r` -/
lemma card_labels (c y : ZMod n) (p : ℕ → ZMod n) (r : ℕ) (hp : Set.InjOn p (Set.Ico 1 r)) :
    #{v : ZMod n | up c v ≤ up c y ∧ ¬ ∀ j ∈ Ico 1 r, p j ≠ v} = #{j ∈ Ico 1 r | up c (p j) ≤ up c y} := by
  have : ({v : ZMod n | up c v ≤ up c y ∧ ¬ ∀ j ∈ Ico 1 r, p j ≠ v} : Finset (ZMod n))
      = ({j ∈ Ico 1 r | up c (p j) ≤ up c y}).image p := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_image, not_forall, ne_eq, not_not]
    constructor
    · rintro ⟨h1, j, hj, h2⟩; exact ⟨j, ⟨hj, by rw [h2]; exact h1⟩, h2⟩
    · rintro ⟨j, ⟨hj, h1⟩, h2⟩; exact ⟨by rw [← h2]; exact h1, j, hj, h2⟩
  rw [this, card_image_of_injOn]
  intro x hx y hy hxy
  simp only [coe_filter, Set.mem_setOf_eq, mem_Ico] at hx hy
  exact hp hx.1 hy.1 hxy

/-- `ρ_r + 1` = number of sites at or below the ball `r` without a label `< r` -/
lemma rho_succ (c : ZMod n) (p : ℕ → ZMod n) (r : ℕ) (hr : 1 ≤ r) (hp : Set.InjOn p (Set.Icc 1 r)) :
    rho c p r + 1 = #{v : ZMod n | up c v ≤ up c (p r) ∧ ∀ j ∈ Ico 1 r, p j ≠ v} := by
  have hY : ∀ j ∈ Ico 1 r, p j ≠ p r := fun j hj h => by
    rw [mem_Ico] at hj
    have := hp (Set.mem_Icc.2 ⟨hj.1, by omega⟩) (Set.mem_Icc.2 ⟨hr, le_rfl⟩) h; omega
  have : ({v : ZMod n | up c v ≤ up c (p r) ∧ ∀ j ∈ Ico 1 r, p j ≠ v} : Finset (ZMod n))
      = insert (p r) ({v : ZMod n | up c v < up c (p r) ∧ ∀ j ∈ Ico 1 r, p j ≠ v} : Finset (ZMod n)) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exact Or.inl (up_inj h)
      · exact Or.inr ⟨h, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · subst h; exact ⟨le_rfl, hY⟩
      · exact ⟨h1.le, h2⟩
  rw [this, card_insert_of_notMem (by simp)]
  rfl

/-- exact comparison of `ρ_i` in two neighbouring rows -/
lemma rho_step {m : ℕ} {a b : ℕ → ZMod n} (ha : Set.InjOn a (Set.Icc 1 m)) (hb : Set.InjOn b (Set.Icc 1 (m+1)))
    (h : IsStep m a b) {i : ℕ} (hi : i ∈ Icc 1 m) :
    rho (b (m+1)) a i + #{j ∈ Ico 1 i | up (b (m+1)) (a j) ≤ up (b (m+1)) (a i)}
      = rho (b (m+1)) b i + #(trav m a b i) + #{j ∈ Ico 1 i | up (b (m+1)) (b j) ≤ up (b (m+1)) (a i)} := by
  set c := b (m+1) with hc
  have hi' := mem_Icc.1 hi
  have lin := step_lin h hi
  rw [← hc] at lin
  have haI : Set.InjOn a (Set.Ico 1 i) := ha.mono (fun j hj => by
    rw [Set.mem_Ico] at hj; exact Set.mem_Icc.2 ⟨hj.1, by omega⟩)
  have hbI : Set.InjOn b (Set.Ico 1 i) := hb.mono (fun j hj => by
    rw [Set.mem_Ico] at hj; exact Set.mem_Icc.2 ⟨hj.1, by omega⟩)
  have e1 := rho_succ c a i hi'.1 (ha.mono (Set.Icc_subset_Icc_right hi'.2))
  have e2 := rho_succ c b i hi'.1 (hb.mono (Set.Icc_subset_Icc_right (by omega)))
  have e3 := card_labels c (a i) a i haI
  have e4 := card_labels c (a i) b i hbI
  have split : ∀ p : ℕ → ZMod n,
      #{v : ZMod n | up c v ≤ up c (a i) ∧ ∀ j ∈ Ico 1 i, p j ≠ v}
        + #{v : ZMod n | up c v ≤ up c (a i) ∧ ¬ ∀ j ∈ Ico 1 i, p j ≠ v} = #{v : ZMod n | up c v ≤ up c (a i)} := by
    intro p
    have h := Finset.card_filter_add_card_filter_not (s := ({v : ZMod n | up c v ≤ up c (a i)} : Finset (ZMod n))) (fun v => ∀ j ∈ Ico 1 i, p j ≠ v)
    rw [filter_filter, filter_filter] at h
    exact h
  have key : #{v : ZMod n | up c v ≤ up c (a i) ∧ ∀ j ∈ Ico 1 i, b j ≠ v}
      = #{v : ZMod n | up c v ≤ up c (b i) ∧ ∀ j ∈ Ico 1 i, b j ≠ v} + #(trav m a b i) := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, trav]
      have hv := up_lt c v
      have hav := up_lt c (a i)
      rw [up_cut c v (a i), up_cut c (b i) (a i), if_pos lin.1]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : up c v ≤ up c (b i)
        · exact Or.inl ⟨h3, h2⟩
        · right
          rw [if_pos h1]
          refine ⟨by omega, fun j hj hjv => ?_⟩
          rcases Nat.lt_or_ge j i with h4 | h4
          · exact h2 j (mem_Ico.2 ⟨(mem_Icc.1 hj).1, h4⟩) hjv
          · have := lin.2 j (mem_Icc.2 ⟨h4, (mem_Icc.1 hj).2⟩) (by rw [hjv]; omega)
            rw [hjv] at this; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1.trans lin.1, h2⟩
        · refine ⟨?_, fun j hj => h2 j (mem_Icc.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)⟩
          by_contra h3
          rw [if_neg h3] at h1; omega
    · rw [disjoint_left]
      intro v h1 h2
      simp only [mem_filter, mem_univ, true_and, trav] at h1 h2
      have hv := up_lt c v
      have hav := up_lt c (a i)
      rw [up_cut c v (a i), up_cut c (b i) (a i), if_pos lin.1, if_pos (h1.1.trans lin.1)] at h2
      omega
  have s1 := split a
  have s2 := split b
  omega

/-- `A_i` of a labelled row with `M` balls -/
def A (p : ℕ → ZMod n) (M i : ℕ) : ℕ := ∑ r ∈ Ico i M, alpha p r

lemma A_eq (c : ZMod n) (p : ℕ → ZMod n) (i : ℕ) (hi : 1 ≤ i) (M : ℕ) (hM : i ≤ M) (hp : Set.InjOn p (Set.Icc 1 M)) :
    (A p M i : ℤ) = rho c p i - rho c p M - ((M:ℤ) - i)
      + ∑ r ∈ Ico i M, (if up c (p r) < up c (p (r+1)) then (n : ℤ) - r else 0) := by
  induction M, hM using Nat.le_induction with
  | base => simp [A]
  | succ M hM ih =>
    have h1 := ih (hp.mono (Set.Icc_subset_Icc_right (by omega)))
    have h2 := alpha_eq c p M (by omega) hp
    have h3 : A p (M+1) i = A p M i + alpha p M := by unfold A; rw [sum_Ico_succ_top hM]
    rw [h3, sum_Ico_succ_top hM]; push_cast; linarith

lemma rho_zero (c : ZMod n) (p : ℕ → ZMod n) (r : ℕ) (h : p r = c) : rho c p r = 0 := by
  unfold rho; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
  simp only [mem_filter, h, up_self] at hv; omega

/-- the change of `A_i` in one step -/
lemma A_step {m : ℕ} {a b : ℕ → ZMod n} (ha : Set.InjOn a (Set.Icc 1 m)) (hb : Set.InjOn b (Set.Icc 1 (m+1)))
    {i : ℕ} (hi : i ∈ Icc 1 m) :
    (A b (m+1) i : ℤ) = A a m i + rho (b (m+1)) b i - rho (b (m+1)) a i + rho (b (m+1)) a m - 1
      + ∑ r ∈ Ico i m, ((if up (b (m+1)) (b r) < up (b (m+1)) (b (r+1)) then (n : ℤ) - r else 0)
          - (if up (b (m+1)) (a r) < up (b (m+1)) (a (r+1)) then (n : ℤ) - r else 0)) := by
  have hi' := mem_Icc.1 hi
  have h1 := A_eq (b (m+1)) b i hi'.1 (m+1) (by omega) hb
  have h2 := A_eq (b (m+1)) a i hi'.1 m hi'.2 ha
  have h3 := rho_zero (b (m+1)) b (m+1) rfl
  rw [sum_Ico_succ_top hi'.2, if_neg (by rw [up_self]; omega : ¬ up (b (m+1)) (b m) < up (b (m+1)) (b (m+1)))] at h1
  rw [sum_sub_distrib]
  rw [h3] at h1
  push_cast at h1 h2 ⊢
  linarith

lemma rho_le (c : ZMod n) (a : ℕ → ZMod n) (m : ℕ) (hm : 1 ≤ m) (ha : Set.InjOn a (Set.Icc 1 m)) :
    rho c a m + m ≤ n := by
  have h1 := rho_succ c a m hm ha
  have h2 := card_free a m (ha.mono (fun j hj => by rw [Set.mem_Ico] at hj; exact Set.mem_Icc.2 ⟨hj.1, by omega⟩))
  have h3 : #{v : ZMod n | up c v ≤ up c (a m) ∧ ∀ j ∈ Ico 1 m, a j ≠ v} ≤ #{v : ZMod n | ∀ j ∈ Ico 1 m, a j ≠ v} := by
    apply card_le_card; intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.2
  omega

lemma rho_full (c : ZMod n) (a : ℕ → ZMod n) (m : ℕ) (hm : 1 ≤ m) (ha : Set.InjOn a (Set.Icc 1 m))
    (he : ∀ v, up c (a m) < up c v → ∃ j ∈ Icc 1 m, a j = v) : rho c a m + m = n := by
  have h1 := rho_succ c a m hm ha
  have h2 := card_free a m (ha.mono (fun j hj => by rw [Set.mem_Ico] at hj; exact Set.mem_Icc.2 ⟨hj.1, by omega⟩))
  have h3 : ({v : ZMod n | up c v ≤ up c (a m) ∧ ∀ j ∈ Ico 1 m, a j ≠ v} : Finset (ZMod n))
      = ({v : ZMod n | ∀ j ∈ Ico 1 m, a j ≠ v} : Finset (ZMod n)) := by
    ext v; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hc
    obtain ⟨j, hj, hjv⟩ := he v (by omega)
    rw [mem_Icc] at hj
    rcases Nat.lt_or_ge j m with h4 | h4
    · exact h j (mem_Ico.2 ⟨hj.1, h4⟩) hjv
    · have : j = m := by omega
      subst this; rw [hjv] at hc; omega
  rw [h3] at h1; omega

/-- **The inequality of one step.** -/
theorem step_le {m : ℕ} {a b : ℕ → ZMod n} (ha : Set.InjOn a (Set.Icc 1 m)) (hb : Set.InjOn b (Set.Icc 1 (m+1)))
    (h : IsStep m a b) {i : ℕ} (hi : i ∈ Icc 1 m) :
    (A b (m+1) i : ℤ) + #(trav m a b i) ≤ A a m i + (n - (m+1 : ℕ)) := by
  have hi' := mem_Icc.1 hi
  have h1 := A_step ha hb hi
  have h2 := rho_step ha hb h hi
  have h3 := rho_le (b (m+1)) a m (by omega) ha
  have h4 : #{j ∈ Ico 1 i | up (b (m+1)) (a j) ≤ up (b (m+1)) (a i)}
      ≤ #{j ∈ Ico 1 i | up (b (m+1)) (b j) ≤ up (b (m+1)) (a i)} := by
    apply card_le_card; intro j hj
    simp only [mem_filter, mem_Ico] at hj ⊢
    exact ⟨hj.1, (step_lin h (mem_Icc.2 ⟨hj.1.1, by omega⟩)).1.trans hj.2⟩
  have h5 : ∑ r ∈ Ico i m, ((if up (b (m+1)) (b r) < up (b (m+1)) (b (r+1)) then (n : ℤ) - r else 0)
          - (if up (b (m+1)) (a r) < up (b (m+1)) (a (r+1)) then (n : ℤ) - r else 0)) ≤ 0 := by
    apply sum_nonpos; intro r hr
    rw [mem_Ico] at hr
    have l1 := (step_lin h (s := r) (mem_Icc.2 ⟨by omega, by omega⟩)).2 (r+1) (mem_Icc.2 ⟨by omega, by omega⟩)
    have l2 := (step_lin h (s := r+1) (mem_Icc.2 ⟨by omega, by omega⟩)).1
    have hrn : (r:ℤ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    split_ifs with g1 g2 g2
    · simp
    · exact absurd (lt_of_lt_of_le (l1 g1) l2) g2
    · linarith
    · simp
  push_cast
  omega

/-- **The equality case of one step.** Every labelled row `b` with `m+1` balls has, for every `i`, a predecessor for which
the inequality is an equality, and no path `j < i` moves. -/
theorem step_eq {m : ℕ} {b : ℕ → ZMod n} (hb : Set.InjOn b (Set.Icc 1 (m+1))) {i : ℕ} (hi : i ∈ Icc 1 m) :
    ∃ a : ℕ → ZMod n, Set.InjOn a (Set.Icc 1 m) ∧ IsStep m a b ∧ (∀ j ∈ Ico 1 i, trav m a b j = ∅) ∧
      (A b (m+1) i : ℤ) + #(trav m a b i) = A a m i + (n - (m+1 : ℕ)) := by
  have hi' := mem_Icc.1 hi
  obtain ⟨c, hc⟩ : ∃ c, c = b (m+1) := ⟨_, rfl⟩
  -- the smallest `k ≥ i` such that `b` decreases on `k..m`
  have hex : ∃ k, i ≤ k ∧ k ≤ m ∧ ∀ s, k ≤ s → s < m → up c (b (s+1)) < up c (b s) :=
    ⟨m, hi'.2, le_rfl, fun s h1 h2 => by omega⟩
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  have hkmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  set k := Nat.find hex with hkdef
  have hbne : ∀ s t, 1 ≤ s → s ≤ m+1 → 1 ≤ t → t ≤ m+1 → s ≠ t → up c (b s) ≠ up c (b t) :=
    fun s t h1 h2 h3 h4 h5 h6 => h5 (hb (Set.mem_Icc.2 ⟨h1, h2⟩) (Set.mem_Icc.2 ⟨h3, h4⟩) (up_inj h6))
  have hbk : i < k → up c (b (k-1)) < up c (b k) := by
    intro hik
    by_contra hcon
    have hne := hbne (k-1) k (by omega) (by omega) (by omega) (by omega) (by omega)
    refine hkmin (k-1) (by omega) ⟨by omega, by omega, fun s h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; omega
    · exact hk3 s (by omega) h2
  have mono : ∀ q : ℕ → ZMod n, (∀ s, k ≤ s → s < m → up c (q (s+1)) < up c (q s)) →
      ∀ s t, k ≤ s → s ≤ t → t ≤ m → up c (q t) ≤ up c (q s) := by
    intro q hq s t h1 h2
    induction t, h2 using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ t ht ih => intro h3; exact (hq t (by omega) (by omega)).le.trans (ih (by omega))
  -- admissible upper rows
  let P : (ℕ → ZMod n) → Prop := fun a => (∀ s ∈ Ico 1 k, a s = b s) ∧ (∀ s ∈ Icc k m, up c (b s) ≤ up c (a s)) ∧
    (∀ s, k ≤ s → s < m → up c (a (s+1)) < up c (a s)) ∧ Set.InjOn a (Set.Icc 1 m)
  have hPb : P b := ⟨fun _ _ => rfl, fun _ _ => le_rfl, hk3, hb.mono (Set.Icc_subset_Icc_right (by omega))⟩
  -- push the balls up as long as possible
  have climb : ∀ d : ℕ, ∀ a, P a → m * n ≤ ∑ s ∈ Icc 1 m, up c (a s) + d →
      ∃ a, P a ∧ ∀ v, up c (a m) < up c v → ∃ j ∈ Icc 1 m, a j = v := by
    intro d
    induction d with
    | zero =>
      intro a _ hd
      exfalso
      have : ∑ s ∈ Icc 1 m, up c (a s) < ∑ s ∈ Icc 1 m, n :=
        sum_lt_sum_of_nonempty ⟨i, hi⟩ (fun s _ => up_lt c (a s))
      simp at this; omega
    | succ d ih =>
      intro a hPa hd
      by_cases hv : ∀ v, up c (a m) < up c v → ∃ j ∈ Icc 1 m, a j = v
      · exact ⟨a, hPa, hv⟩
      · push_neg at hv
        obtain ⟨v, hv1, hv2⟩ := hv
        obtain ⟨p1, p2, p3, p4⟩ := hPa
        have hex2 : ∃ t, k ≤ t ∧ t ≤ m ∧ up c (a t) < up c v := ⟨m, hk2, le_rfl, hv1⟩
        obtain ⟨t1, t2, t3⟩ := Nat.find_spec hex2
        have htmin := fun j (hj : j < Nat.find hex2) => Nat.find_min hex2 hj
        set t := Nat.find hex2 with ht
        refine ih (Function.update a t v) ⟨?_, ?_, ?_, ?_⟩ ?_
        · intro s hs; rw [mem_Ico] at hs; rw [Function.update_of_ne (by omega)]; exact p1 s (mem_Ico.2 hs)
        · intro s hs
          by_cases hst : s = t
          · subst hst; rw [Function.update_self]; exact (p2 _ hs).trans t3.le
          · rw [Function.update_of_ne hst]; exact p2 s hs
        · intro s h1 h2
          by_cases hst : s = t
          · rw [hst, Function.update_self, Function.update_of_ne (by omega)]
            exact (p3 t (by omega) (by omega)).trans t3
          · by_cases hst2 : s + 1 = t
            · rw [hst2, Function.update_self, Function.update_of_ne hst]
              have h4 := htmin s (by omega)
              have h5 : up c (a s) ≠ up c v := fun h => hv2 s (mem_Icc.2 ⟨by omega, by omega⟩) (up_inj h)
              by_contra h6
              exact h4 ⟨h1, by omega, by omega⟩
            · rw [Function.update_of_ne hst, Function.update_of_ne hst2]; exact p3 s h1 h2
        · intro x hx y hy hxy
          rw [Set.mem_Icc] at hx hy
          by_cases hxt : x = t <;> by_cases hyt : y = t
          · omega
          · rw [hxt, Function.update_self, Function.update_of_ne hyt] at hxy
            exact absurd hxy.symm (hv2 y (mem_Icc.2 hy))
          · rw [hyt, Function.update_self, Function.update_of_ne hxt] at hxy
            exact absurd hxy (hv2 x (mem_Icc.2 hx))
          · rw [Function.update_of_ne hxt, Function.update_of_ne hyt] at hxy
            exact p4 (Set.mem_Icc.2 hx) (Set.mem_Icc.2 hy) hxy
        · have : ∑ s ∈ Icc 1 m, up c (a s) < ∑ s ∈ Icc 1 m, up c (Function.update a t v s) := by
            apply sum_lt_sum
            · intro s _
              by_cases hst : s = t
              · rw [hst, Function.update_self]; exact t3.le
              · rw [Function.update_of_ne hst]
            · exact ⟨t, mem_Icc.2 ⟨by omega, t2⟩, by rw [Function.update_self]; exact t3⟩
          omega
  obtain ⟨a, ⟨p1, p2, p3, p4⟩, hfull⟩ := climb (m * n) b hPb (by omega)
  have hstep : IsStep m a b := by
    intro s hs j hj
    rw [mem_Icc] at hs hj
    rcases Nat.lt_or_ge s k with h | h
    · rw [p1 s (mem_Ico.2 ⟨hs.1, h⟩), up_self]; omega
    · have q1 := p2 s (mem_Icc.2 ⟨h, hs.2⟩)
      have q2 : up c (b j) ≤ up c (b s) := by
        rcases Nat.lt_or_ge j (m+1) with h1 | h1
        · exact mono b hk3 s j h hj.1 (by omega)
        · have : j = m+1 := by omega
          rw [this, ← hc, up_self]; omega
      rw [up_cut c (b s) (a s), up_cut c (b j) (a s), if_pos q1, if_pos (q2.trans q1)]; omega
  have htrav : ∀ j ∈ Ico 1 k, trav m a b j = ∅ := by
    intro j hj
    unfold trav; rw [eq_empty_iff_forall_notMem]; intro v hv
    simp only [mem_filter, p1 j hj, up_self] at hv; omega
  refine ⟨a, p4, hstep, fun j hj => htrav j (by rw [mem_Ico] at hj ⊢; omega), ?_⟩
  have h1 := A_step p4 hb hi
  have h2 := rho_step p4 hb hstep hi
  rw [← hc] at h1 h2
  have h3 := rho_full c a m (by omega) p4 hfull
  have h4 : ({j ∈ Ico 1 i | up c (a j) ≤ up c (a i)} : Finset ℕ) = {j ∈ Ico 1 i | up c (b j) ≤ up c (a i)} := by
    apply filter_congr; intro j hj
    rw [p1 j (by rw [mem_Ico] at hj ⊢; omega)]
  have h5 : ∑ r ∈ Ico i m, ((if up c (b r) < up c (b (r+1)) then (n : ℤ) - r else 0)
          - (if up c (a r) < up c (a (r+1)) then (n : ℤ) - r else 0)) = 0 := by
    apply sum_eq_zero; intro r hr
    rw [mem_Ico] at hr
    rcases Nat.lt_or_ge r k with h | h
    · have e1 := p1 r (mem_Ico.2 ⟨by omega, h⟩)
      rcases Nat.lt_or_ge (r+1) k with h' | h'
      · rw [e1, p1 (r+1) (mem_Ico.2 ⟨by omega, h'⟩)]; simp
      · have hrk : r + 1 = k := by omega
        have g1 := hbk (by omega)
        have g2 : k - 1 = r := by omega
        rw [g2, ← hrk] at g1
        have g3 := p2 (r+1) (mem_Icc.2 ⟨by omega, by omega⟩)
        rw [if_pos g1, e1, if_pos (lt_of_lt_of_le g1 g3)]; simp
    · have g1 := hk3 r h hr.2
      have g2 := p3 r h hr.2
      rw [if_neg (by omega), if_neg (by omega)]; simp
  rw [h4] at h2
  rw [h5] at h1
  push_cast
  omega

/-- `p R s` is the site of the ball `s` in row `R`. A multiline queue with rows `1..M` is a sequence of rows of `1, 2, …, M`
balls; its labels are determined by the bully paths, so it is the same as a sequence of labelled rows `p` with `IsStep`. -/
def IsQueue (M : ℕ) (p : ℕ → ℕ → ZMod n) : Prop :=
  (∀ R ∈ Icc 1 M, Set.InjOn (p R) (Set.Icc 1 R)) ∧ ∀ R ∈ Ico 1 M, IsStep R (p R) (p (R+1))

/-- `z_{R,s}`: vacancies of row `R` which are met by path `s` but by no earlier path -/
def z (p : ℕ → ℕ → ZMod n) (R s : ℕ) : ℕ :=
  #(trav (R-1) (p (R-1)) (p R) s \ (Ico 1 s).biUnion (trav (R-1) (p (R-1)) (p R)))

/-- the exponent of `x_i` in the weight of the multiline queue with rows `1..M` ([KW, Def. 8.2]) -/
def expo (M : ℕ) (p : ℕ → ℕ → ZMod n) (i : ℕ) : ℤ :=
  ∑ R ∈ Ioc i M, ((n:ℤ) - R - z p R i) + ∑ j ∈ Ico 1 i, (z p i j : ℤ)

lemma expo_succ (M : ℕ) (p : ℕ → ℕ → ZMod n) (i : ℕ) (h : i ≤ M) :
    expo (M+1) p i = expo M p i + ((n:ℤ) - (M+1 : ℕ) - z p (M+1) i) := by
  unfold expo
  have : Ioc i (M+1) = insert (M+1) (Ioc i M) := by ext x; simp only [mem_Ioc, mem_insert]; omega
  rw [this, sum_insert (by simp)]; ring

theorem expo_ge (i : ℕ) (hi : 1 ≤ i) (M : ℕ) (hM : i ≤ M) (p : ℕ → ℕ → ZMod n) (hp : IsQueue M p) :
    (A (p M) M i : ℤ) ≤ expo M p i := by
  induction M, hM using Nat.le_induction with
  | base =>
    unfold expo A; simp only [Ico_self, sum_empty, Ioc_self, Nat.cast_zero, zero_add]
    exact sum_nonneg (fun _ _ => by positivity)
  | succ M hM ih =>
    have h1 := ih ⟨fun R hR => hp.1 R (by rw [mem_Icc] at hR ⊢; omega), fun R hR => hp.2 R (by rw [mem_Ico] at hR ⊢; omega)⟩
    have h2 := step_le (hp.1 M (mem_Icc.2 ⟨by omega, by omega⟩)) (hp.1 (M+1) (mem_Icc.2 ⟨by omega, le_rfl⟩))
      (hp.2 M (mem_Ico.2 ⟨by omega, by omega⟩)) (i := i) (mem_Icc.2 ⟨hi, hM⟩)
    have h3 : z p (M+1) i ≤ #(trav M (p M) (p (M+1)) i) := card_le_card sdiff_subset
    rw [expo_succ M p i hM]
    omega

theorem expo_eq (i : ℕ) (hi : 1 ≤ i) (M : ℕ) (hM : i ≤ M) (w : ℕ → ZMod n) (hw : Set.InjOn w (Set.Icc 1 M)) :
    ∃ p, IsQueue M p ∧ p M = w ∧ expo M p i = A w M i := by
  induction M, hM using Nat.le_induction generalizing w with
  | base =>
    have ht : ∀ (R s : ℕ), trav (n := n) (R-1) w w s = ∅ := by
      intro R s; unfold trav; rw [eq_empty_iff_forall_notMem]; intro v hv
      simp only [mem_filter, up_self] at hv; omega
    refine ⟨fun _ => w, ⟨fun R hR => hw.mono (Set.Icc_subset_Icc_right (mem_Icc.1 hR).2), ?_⟩, rfl, ?_⟩
    · intro R _ s _ j _; simp
    · unfold expo A z; simp [ht]
  | succ M hM ih =>
    obtain ⟨a, h1, h2, h3, h4⟩ := step_eq hw (i := i) (mem_Icc.2 ⟨hi, hM⟩)
    obtain ⟨p, hp, hpM, hpe⟩ := ih a h1
    have u : ∀ R, R ≤ M → Function.update p (M+1) w R = p R := fun R hR => Function.update_of_ne (by omega) _ _
    have u1 : Function.update p (M+1) w (M+1) = w := Function.update_self _ _ _
    refine ⟨Function.update p (M+1) w, ⟨?_, ?_⟩, u1, ?_⟩
    · intro R hR; rw [mem_Icc] at hR
      rcases Nat.lt_or_ge M R with h | h
      · have : R = M+1 := by omega
        rw [this, u1]; exact hw
      · rw [u R h]; exact hp.1 R (mem_Icc.2 ⟨hR.1, h⟩)
    · intro R hR; rw [mem_Ico] at hR
      rcases Nat.lt_or_ge R M with h | h
      · rw [u R h.le, u (R+1) h]; exact hp.2 R (mem_Ico.2 ⟨hR.1, h⟩)
      · have : R = M := by omega
        rw [this, u M le_rfl, u1, hpM]; exact h2
    · rw [expo_succ M _ i hM]
      have e1 : expo M (Function.update p (M+1) w) i = expo M p i := by
        unfold expo z
        congr 1
        · apply sum_congr rfl; intro R hR; rw [mem_Ioc] at hR; rw [u R hR.2, u (R-1) (by omega)]
        · apply sum_congr rfl; intro j _; rw [u i hM, u (i-1) (by omega)]
      have e2 : z (Function.update p (M+1) w) (M+1) i = #(trav M a w i) := by
        unfold z
        rw [Nat.add_sub_cancel, u M le_rfl, u1, hpM]
        have : (Ico 1 i).biUnion (trav M a w) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro v hv
          rw [mem_biUnion] at hv
          obtain ⟨j, hj, hv⟩ := hv
          rw [h3 j hj] at hv; exact absurd hv (notMem_empty v)
        rw [this, sdiff_empty]
      rw [e1, e2, hpe]
      omega

/-- **Monomial factor theorem, combinatorial form.** Let `w` be a labelled last row on a ring of `n` sites, that is, an
arrangement of `1, …, n` in which the site without a ball has the letter `n`. Among all multiline queues with last row `w`, the
smallest exponent of `x_i` in the weight is `α_i(w) + α_{i+1}(w) + … + α_{n-2}(w)`. -/
theorem monomial_factor (w : ℕ → ZMod n) (hw : Set.InjOn w (Set.Icc 1 (n-1))) (i : ℕ) (hi : i ∈ Icc 1 (n-1)) :
    IsLeast {e : ℤ | ∃ p, IsQueue (n-1) p ∧ p (n-1) = w ∧ e = expo (n-1) p i} ((∑ r ∈ Ico i (n-1), alpha w r : ℕ) : ℤ) := by
  rw [mem_Icc] at hi
  constructor
  · obtain ⟨p, h1, h2, h3⟩ := expo_eq i hi.1 (n-1) hi.2 w hw
    exact ⟨p, h1, h2, h3.symm⟩
  · rintro e ⟨p, h1, h2, rfl⟩
    have := expo_ge i hi.1 (n-1) hi.2 p h1
    rw [h2] at this; exact this

end MonomialFactor

#print axioms MonomialFactor.monomial_factor
