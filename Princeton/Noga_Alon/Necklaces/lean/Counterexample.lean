import Mathlib

/-!
# A counterexample to Conjecture 1.2 of Alon, Grabarz, Grytczuk and Wieclawska (arXiv 2612.09956)

The conjecture: a necklace with `k` colours, the number of beads of every colour divisible by `t`, and
nonnegative bead values, has a fair EF1 `t`-splitting with at most `(t-1)(k+1)` cuts.

Here it is refuted for `t = 3`, `k = 2` with 18 beads: colours 000000000111111111 and
values 0 0 0 2 7 2 2 5 5 5 5 2 2 7 2 0 0 0.
-/

open Finset

namespace Necklace

/-- bundle of thief `j` -/
def bundle {n t : ℕ} (f : Fin n → Fin t) (j : Fin t) : Finset (Fin n) := univ.filter (fun i => f i = j)

/-- number of cuts: positions `i` such that beads `i` and `i+1` have different owners -/
def cuts {n t : ℕ} (f : Fin n → Fin t) : ℕ :=
  (univ.filter (fun i : Fin n => ∃ h : i.val + 1 < n, f i ≠ f ⟨i.val + 1, h⟩)).card

/-- every thief gets the same number of beads of each colour -/
def Fair {n t k : ℕ} (col : Fin n → Fin k) (f : Fin n → Fin t) : Prop :=
  ∀ c : Fin k, ∀ i j : Fin t,
    ((bundle f i).filter (fun x => col x = c)).card = ((bundle f j).filter (fun x => col x = c)).card

/-- Definition 1.1 of the paper: `v(B_i) ≥ v(B_j) - M(B_j)`; `M(∅) = 0`. -/
def EF1 {n t : ℕ} (v : Fin n → ℝ) (f : Fin n → Fin t) : Prop :=
  ∀ i j : Fin t, ∀ m : ℝ, (∀ x ∈ bundle f j, v x ≤ m) → (m = 0 ∧ bundle f j = ∅ ∨ ∃ x ∈ bundle f j, v x = m) →
    ∑ x ∈ bundle f j, v x - m ≤ ∑ x ∈ bundle f i, v x

/-- Conjecture 1.2 -/
def Conjecture : Prop :=
  ∀ (t k n : ℕ) (col : Fin n → Fin k) (v : Fin n → ℝ), 1 ≤ t → 1 ≤ k → (∀ x, 0 ≤ v x) →
    (∀ c, t ∣ (univ.filter (fun x => col x = c)).card) →
    ∃ f : Fin n → Fin t, Fair col f ∧ EF1 v f ∧ cuts f ≤ (t - 1) * (k + 1)

/-! ## The example -/

def vals : List ℕ := [0,0,0,2,7,2,2,5,5,5,5,2,2,7,2,0,0,0]
def V (i : ℕ) : ℕ := vals.getD i 0
def C (i : ℕ) : ℕ := if i < 9 then 0 else 1

/-- running data after the first `m` beads, for owners `g : ℕ → ℕ` -/
structure St where
  last : ℕ
  cut : ℕ
  a0 : ℕ   -- number of beads of colour 0 of thieves 0,1,2
  a1 : ℕ
  a2 : ℕ
  b0 : ℕ   -- colour 1
  b1 : ℕ
  b2 : ℕ
  s0 : ℕ   -- values
  s1 : ℕ
  s2 : ℕ
  m0 : ℕ   -- largest values
  m1 : ℕ
  m2 : ℕ

def step (i j : ℕ) (s : St) : St :=
  let x := V i
  let c := C i
  { last := j
    cut := s.cut + (if i = 0 ∨ s.last = j then 0 else 1)
    a0 := s.a0 + if j = 0 ∧ c = 0 then 1 else 0
    a1 := s.a1 + if j = 1 ∧ c = 0 then 1 else 0
    a2 := s.a2 + if j = 2 ∧ c = 0 then 1 else 0
    b0 := s.b0 + if j = 0 ∧ c = 1 then 1 else 0
    b1 := s.b1 + if j = 1 ∧ c = 1 then 1 else 0
    b2 := s.b2 + if j = 2 ∧ c = 1 then 1 else 0
    s0 := s.s0 + if j = 0 then x else 0
    s1 := s.s1 + if j = 1 then x else 0
    s2 := s.s2 + if j = 2 then x else 0
    m0 := max s.m0 (if j = 0 then x else 0)
    m1 := max s.m1 (if j = 1 then x else 0)
    m2 := max s.m2 (if j = 2 then x else 0) }

def small (s : St) : Bool :=
  s.cut ≤ 6 && s.a0 ≤ 3 && s.a1 ≤ 3 && s.a2 ≤ 3 && s.b0 ≤ 3 && s.b1 ≤ 3 && s.b2 ≤ 3

/-- some thief envies another one by more than one bead -/
def envy (s : St) : Bool :=
  let lo := min s.s0 (min s.s1 s.s2)
  lo + s.m0 < s.s0 || lo + s.m1 < s.s1 || lo + s.m2 < s.s2

/-- search over all owners of the last `r` beads; `true` = every small completion has envy -/
def go : ℕ → St → Bool
  | 0, s => !small s || envy s
  | r + 1, s => !small s ||
      (go r (step (17 - r) 0 s) && go r (step (17 - r) 1 s) && go r (step (17 - r) 2 s))

def init : St := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

theorem search : go 18 init = true := by decide +kernel

def run (g : ℕ → ℕ) : ℕ → St
  | 0 => init
  | m + 1 => step m (g m) (run g m)

lemma le_dec {a b c : ℕ} (h : decide (a + b ≤ c) = true) : decide (a ≤ c) = true :=
  decide_eq_true ((Nat.le_add_right a b).trans (of_decide_eq_true h))

lemma small_mono (g : ℕ → ℕ) (m : ℕ) (h : small (run g (m+1)) = true) : small (run g m) = true := by
  simp only [small, run, step, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨⟨⟨⟨⟨le_dec h1, le_dec h2⟩, le_dec h3⟩, le_dec h4⟩, le_dec h5⟩, le_dec h6⟩, le_dec h7⟩

lemma small_of_le (g : ℕ → ℕ) {m m' : ℕ} (hm : m ≤ m') (h : small (run g m') = true) : small (run g m) = true := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih (small_mono g _ h)

lemma go_sound (g : ℕ → ℕ) (hg : ∀ i, g i < 3) (hs : small (run g 18) = true) :
    ∀ r, r ≤ 18 → go r (run g (18 - r)) = true → envy (run g 18) = true := by
  intro r
  induction r with
  | zero => intro _ h; simpa [go, hs] using h
  | succ r ih =>
    intro hr h
    have hsm : small (run g (18 - (r+1))) = true := small_of_le g (by omega) hs
    have e : 18 - r = (18 - (r+1)) + 1 := by omega
    apply ih (by omega)
    rw [e]
    simp only [go, hsm, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    have e2 : 18 - (r+1) = 17 - r := by omega
    simp only [run]
    have := hg (18 - (r+1))
    rw [e2] at h this ⊢
    obtain h0 | h1 | h2 : g (17 - r) = 0 ∨ g (17 - r) = 1 ∨ g (17 - r) = 2 := by omega
    · rw [h0]; exact h.1.1
    · rw [h1]; exact h.1.2
    · rw [h2]; exact h.2

theorem envy_of_small (g : ℕ → ℕ) (hg : ∀ i, g i < 3) (hs : small (run g 18) = true) :
    envy (run g 18) = true :=
  go_sound g hg hs 18 le_rfl (by simpa [run] using search)

/-! ## Link between the running data and the definitions -/

def colF (i : Fin 18) : Fin 2 := if i.val < 9 then 0 else 1
def valF (i : Fin 18) : ℝ := (V i.val : ℝ)

def ext (f : Fin 18 → Fin 3) (i : ℕ) : ℕ := if h : i < 18 then (f ⟨i, h⟩).val else 0

lemma ext_lt (f : Fin 18 → Fin 3) (i : ℕ) : ext f i < 3 := by
  unfold ext; split
  · exact (f _).isLt
  · omega

lemma ext_val (f : Fin 18 → Fin 3) (i : Fin 18) : ext f i.val = (f i).val := by simp [ext]

/-- the running data in terms of sums over `range m` -/
lemma run_sums (g : ℕ → ℕ) (m : ℕ) :
    (run g m).a0 = ∑ i ∈ range m, (if g i = 0 ∧ C i = 0 then 1 else 0) ∧
    (run g m).a1 = ∑ i ∈ range m, (if g i = 1 ∧ C i = 0 then 1 else 0) ∧
    (run g m).a2 = ∑ i ∈ range m, (if g i = 2 ∧ C i = 0 then 1 else 0) ∧
    (run g m).b0 = ∑ i ∈ range m, (if g i = 0 ∧ C i = 1 then 1 else 0) ∧
    (run g m).b1 = ∑ i ∈ range m, (if g i = 1 ∧ C i = 1 then 1 else 0) ∧
    (run g m).b2 = ∑ i ∈ range m, (if g i = 2 ∧ C i = 1 then 1 else 0) ∧
    (run g m).s0 = ∑ i ∈ range m, (if g i = 0 then V i else 0) ∧
    (run g m).s1 = ∑ i ∈ range m, (if g i = 1 then V i else 0) ∧
    (run g m).s2 = ∑ i ∈ range m, (if g i = 2 then V i else 0) := by
  induction m with
  | zero => simp [run, init]
  | succ m ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := ih
    simp only [run, step, sum_range_succ, h1,h2,h3,h4,h5,h6,h7,h8,h9]
    simp

lemma run_last (g : ℕ → ℕ) (m : ℕ) : (run g (m+1)).last = g m := rfl

lemma run_cut (g : ℕ → ℕ) (m : ℕ) :
    (run g (m+1)).cut = ∑ i ∈ range m, (if g i = g (i+1) then 0 else 1) := by
  induction m with
  | zero => simp [run, init, step]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    show (run g (m+1)).cut + _ = _
    rw [run_last]; simp

lemma run_max (g : ℕ → ℕ) (m : ℕ) :
    (∀ i < m, g i = 0 → V i ≤ (run g m).m0) ∧ (∀ i < m, g i = 1 → V i ≤ (run g m).m1) ∧
    (∀ i < m, g i = 2 → V i ≤ (run g m).m2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intro i hi hj <;> simp only [run, step] <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact le_max_of_le_left (h0 i h hj)
    · subst h; simp [hj]
    · exact le_max_of_le_left (h1 i h hj)
    · subst h; simp [hj]
    · exact le_max_of_le_left (h2 i h hj)
    · subst h; simp [hj]

lemma sum_link (f : Fin 18 → Fin 3) (F : ℕ → ℕ → ℕ) :
    ∑ i ∈ range 18, F i (ext f i) = ∑ i : Fin 18, F i.val (f i).val := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => F i (ext f i)) 18]
  exact sum_congr rfl (fun i _ => by rw [ext_val])

lemma cuts_link (f : Fin 18 → Fin 3) : (run (ext f) 18).cut = cuts f := by
  rw [run_cut (ext f) 17]
  unfold cuts
  rw [card_filter, Fin.sum_univ_castSucc]
  have hl : ¬ ∃ h : (Fin.last 17).val + 1 < 18, f (Fin.last 17) ≠ f ⟨(Fin.last 17).val + 1, h⟩ := by
    rintro ⟨h, -⟩; simp at h
  rw [if_neg hl, add_zero, ← Fin.sum_univ_eq_sum_range (fun i => if ext f i = ext f (i+1) then 0 else 1) 17]
  refine sum_congr rfl (fun i _ => ?_)
  have h1 : i.val < 18 := by omega
  have h2 : i.val + 1 < 18 := by omega
  have e1 : ext f i.val = (f i.castSucc).val := by simp [ext, h1]; rfl
  have e2 : ext f (i.val+1) = (f ⟨i.castSucc.val + 1, by simpa using h2⟩).val := by simp [ext, h2]
  rw [e1, e2]
  by_cases h : f i.castSucc = f ⟨i.castSucc.val + 1, by simpa using h2⟩
  · rw [if_pos (by rw [h]), if_neg]; rintro ⟨_, h'⟩; exact h' h
  · rw [if_neg (by intro h'; exact h (Fin.ext h')), if_pos ⟨by simpa using h2, h⟩]

lemma card_link (f : Fin 18 → Fin 3) (j : Fin 3) (c : Fin 2) :
    ((bundle f j).filter (fun x => colF x = c)).card =
      ∑ i ∈ range 18, (if ext f i = j.val ∧ C i = c.val then 1 else 0) := by
  rw [sum_link f (fun i o => if o = j.val ∧ C i = c.val then 1 else 0), bundle, filter_filter, card_filter]
  refine sum_congr rfl (fun i _ => ?_)
  have : (colF i = c) ↔ (C i.val = c.val) := by
    unfold colF C; split <;> fin_cases c <;> simp
  simp only [this, Fin.ext_iff]

lemma total (c : Fin 2) (f : Fin 18 → Fin 3) :
    ∑ j : Fin 3, ((bundle f j).filter (fun x => colF x = c)).card = 9 := by
  have h : ∀ j, ((bundle f j).filter (fun x => colF x = c)) = (univ.filter (fun x => colF x = c)).filter (fun x => f x = j) := by
    intro j; unfold bundle; rw [filter_comm]
  simp only [h]
  rw [← card_eq_sum_card_fiberwise (f := f) (t := univ) (by intro x _; simp)]
  fin_cases c <;> decide

lemma val_link (f : Fin 18 → Fin 3) (j : Fin 3) :
    ∑ x ∈ bundle f j, valF x = ((∑ i ∈ range 18, (if ext f i = j.val then V i else 0) : ℕ) : ℝ) := by
  rw [sum_link f (fun i o => if o = j.val then V i else 0), bundle, sum_filter]
  push_cast
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Fin.ext_iff, valF]
  

/-- EF1 gives: value minus an upper bound for the largest bead is at most the value of any thief. -/
lemma ef1_use {f : Fin 18 → Fin 3} (h : EF1 valF f) (i j : Fin 3) (M : ℕ)
    (hM : ∀ x : Fin 18, f x = j → V x.val ≤ M) :
    ∑ x ∈ bundle f j, valF x ≤ ∑ x ∈ bundle f i, valF x + M := by
  by_cases hb : (bundle f j).Nonempty
  · obtain ⟨x, hx, hmax⟩ := exists_max_image (bundle f j) valF hb
    have := h i j (valF x) hmax (Or.inr ⟨x, hx, rfl⟩)
    have h2 : valF x ≤ M := by
      have : f x = j := by simpa [bundle] using hx
      unfold valF; exact_mod_cast hM x this
    linarith
  · rw [not_nonempty_iff_eq_empty] at hb
    rw [hb, sum_empty]
    have : 0 ≤ ∑ x ∈ bundle f i, valF x := sum_nonneg (fun x _ => by unfold valF; positivity)
    positivity

/-- **No fair EF1 splitting of the example among three thieves has at most six cuts.** -/
theorem no_splitting (f : Fin 18 → Fin 3) (hfair : Fair colF f) (hef : EF1 valF f) : 7 ≤ cuts f := by
  by_contra hc
  have hc : cuts f ≤ 6 := by omega
  have R := run_sums (ext f) 18
  have X := run_max (ext f) 18
  have hcut := cuts_link f
  have he := envy_of_small (ext f) (ext_lt f)
  generalize run (ext f) 18 = s at R X hcut he
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := R
  obtain ⟨m0, m1, m2⟩ := X
  have t0 := total 0 f
  have t1 := total 1 f
  rw [Fin.sum_univ_three] at t0 t1
  have f0 := hfair 0 0 1
  have f0' := hfair 0 0 2
  have f1 := hfair 1 0 1
  have f1' := hfair 1 0 2
  have k00 : _ = s.a0 := (card_link f 0 0).trans h1.symm
  have k10 : _ = s.a1 := (card_link f 1 0).trans h2.symm
  have k20 : _ = s.a2 := (card_link f 2 0).trans h3.symm
  have k01 : _ = s.b0 := (card_link f 0 1).trans h4.symm
  have k11 : _ = s.b1 := (card_link f 1 1).trans h5.symm
  have k21 : _ = s.b2 := (card_link f 2 1).trans h6.symm
  rw [k00, k10] at f0
  rw [k00, k20] at f0'
  rw [k01, k11] at f1
  rw [k01, k21] at f1'
  rw [k00, k10, k20] at t0
  rw [k01, k11, k21] at t1
  have hs : small s = true := by
    simp only [small, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have he := he hs
  have M0 : ∀ x : Fin 18, f x = 0 → V x.val ≤ s.m0 := fun x hx => m0 x.val x.isLt (by rw [ext_val, hx]; rfl)
  have M1 : ∀ x : Fin 18, f x = 1 → V x.val ≤ s.m1 := fun x hx => m1 x.val x.isLt (by rw [ext_val, hx]; rfl)
  have M2 : ∀ x : Fin 18, f x = 2 → V x.val ≤ s.m2 := fun x hx => m2 x.val x.isLt (by rw [ext_val, hx]; rfl)
  have v0 : _ = (s.s0 : ℝ) := (val_link f 0).trans (by rw [h7]; rfl)
  have v1 : _ = (s.s1 : ℝ) := (val_link f 1).trans (by rw [h8]; rfl)
  have v2 : _ = (s.s2 : ℝ) := (val_link f 2).trans (by rw [h9]; rfl)
  have e01 := ef1_use hef 1 0 _ M0
  have e02 := ef1_use hef 2 0 _ M0
  have e10 := ef1_use hef 0 1 _ M1
  have e12 := ef1_use hef 2 1 _ M1
  have e20 := ef1_use hef 0 2 _ M2
  have e21 := ef1_use hef 1 2 _ M2
  rw [v0, v1] at e01
  rw [v0, v2] at e02
  rw [v1, v0] at e10
  rw [v1, v2] at e12
  rw [v2, v0] at e20
  rw [v2, v1] at e21
  norm_cast at e01 e02 e10 e12 e20 e21
  simp only [envy, Bool.or_eq_true, decide_eq_true_eq] at he
  omega

/-- **Conjecture 1.2 is false.** -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  obtain ⟨f, hf, he, hc⟩ := h 3 2 18 colF valF (by norm_num) (by norm_num)
    (fun x => by unfold valF; positivity) (by intro c; fin_cases c <;> decide)
  have := no_splitting f hf he
  omega

end Necklace

#print axioms Necklace.no_splitting
#print axioms Necklace.conjecture_false
