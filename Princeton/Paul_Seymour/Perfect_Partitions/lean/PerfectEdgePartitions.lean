import Mathlib
/-!
# Perfection thickness 2 and unbounded perfect chromatic index (Seymour, Barbados 2018, Problem 6(e))
`answer_is_no`: for every number `c + 1` of colours there is a finite graph `A ⊔ B`, a union of two comparability graphs, such that in
every colouring of its edges with `c + 1` colours some colour class contains an induced cycle of length five.
Comparability graphs are perfect, and perfect graphs have no induced 5-cycle (both well known, not used here).
-/
namespace PerfectEdgePartitions

/-! ### Ramsey's theorem for pairs, and its product form -/

theorem pre_ramsey (Q : Type) [Fintype Q] (n : ℕ) : ∃ N, ∀ S : Finset ℕ, N ≤ S.card → ∀ f : ℕ → ℕ → Q,
    ∃ h : Fin n → ℕ, StrictMono h ∧ (∀ i, h i ∈ S) ∧ ∃ g : Fin n → Q, ∀ i j, i < j → f (h i) (h j) = g i := by
  classical
  induction n with
  | zero => exact ⟨0, fun S _ f => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨Fintype.card Q * N + 1, fun S hS f => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hc : Fintype.card Q * N ≤ (S.erase (S.min' hne)).card := by rw [Finset.card_erase_of_mem (S.min'_mem hne)]; omega
    obtain ⟨q, hq⟩ : ∃ q : Q, N ≤ ((S.erase (S.min' hne)).filter fun y => f (S.min' hne) y = q).card := by
      by_contra hno; push Not at hno
      have hsum := Finset.card_eq_sum_card_fiberwise (s := S.erase (S.min' hne)) (t := Finset.univ) (f := fun y => f (S.min' hne) y)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      have : Nonempty Q := ⟨f 0 0⟩
      have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset Q)) Finset.univ_nonempty (fun q _ => hno q)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
      omega
    obtain ⟨h, hm, hS', g, hg⟩ := hN _ hq f
    have hmem : ∀ i, h i ∈ S ∧ S.min' hne < h i ∧ f (S.min' hne) (h i) = q := by
      intro i
      have := hS' i
      rw [Finset.mem_filter, Finset.mem_erase] at this
      exact ⟨this.1.2, lt_of_le_of_ne (S.min'_le _ this.1.2) (Ne.symm this.1.1), this.2⟩
    refine ⟨Fin.cons (S.min' hne) h, ?_, ?_, Fin.cons q g, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simpa using (hmem j).2.1
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j => simpa using hm (Fin.succ_lt_succ_iff.1 hij)
    · intro i
      induction i using Fin.cases with
      | zero => simpa using S.min'_mem hne
      | succ i => simpa using (hmem i).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simpa using (hmem j).2.2
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j => simpa using hg i j (Fin.succ_lt_succ_iff.1 hij)

theorem ramsey (Q : Type) [Fintype Q] : ∃ N, ∀ f : ℕ → ℕ → Q,
    ∃ h : Fin 5 → ℕ, StrictMono h ∧ (∀ i, h i < N) ∧ ∃ q, ∀ i j, i < j → f (h i) (h j) = q := by
  classical
  obtain ⟨N, hN⟩ := pre_ramsey Q (Fintype.card Q * 4 + 1)
  refine ⟨N, fun f => ?_⟩
  obtain ⟨h, hm, hS, g, hg⟩ := hN (Finset.range N) (by simp) f
  obtain ⟨q, hq⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := g) (n := 4) (by simp)
  let k := (Finset.univ.filter fun x => g x = q).orderEmbOfCardLe (k := 5) hq
  have hk : ∀ i, g (k i) = q := fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ hq i)).2
  refine ⟨h ∘ k, hm.comp k.strictMono, fun i => Finset.mem_range.1 (hS _), q, fun i j hij => ?_⟩
  exact (hg _ _ (k.strictMono hij)).trans (hk i)

theorem prod_ramsey_fin (k : ℕ) : ∀ (Q : Type) [Fintype Q], ∃ N, ∀ f : (Fin k → ℕ) → (Fin k → ℕ) → Q,
    ∃ h : Fin k → Fin 5 → ℕ, (∀ i, StrictMono (h i)) ∧ (∀ i j, h i j < N) ∧
      ∃ q, ∀ a b : Fin k → Fin 5, (∀ i, a i < b i) → f (fun i => h i (a i)) (fun i => h i (b i)) = q := by
  classical
  induction k with
  | zero =>
    intro Q _
    exact ⟨0, fun f => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, f Fin.elim0 Fin.elim0, fun a b _ => by
      congr 1 <;> exact Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    intro Q _
    obtain ⟨N1, h1⟩ := ih Q
    obtain ⟨N2, h2⟩ := ramsey ((Fin k → Fin N1) → (Fin k → Fin N1) → Q)
    refine ⟨max N1 N2, fun f => ?_⟩
    obtain ⟨h0, m0, b0, G, hG⟩ := h2 fun x y a b => f (Fin.cons x fun i => a i) (Fin.cons y fun i => b i)
    obtain ⟨h, m, b, q, hq⟩ := h1 fun a b => f (Fin.cons (h0 0) a) (Fin.cons (h0 1) b)
    refine ⟨Fin.cons h0 h, ?_, ?_, q, ?_⟩
    · intro i; induction i using Fin.cases with
      | zero => simpa using m0
      | succ i => simpa using m i
    · intro i j; induction i using Fin.cases with
      | zero => simpa using Or.inr (b0 j)
      | succ i => simpa using Or.inl (b i j)
    · intro u v huv
      have e : ∀ u : Fin (k + 1) → Fin 5, (fun i => (Fin.cons h0 h : Fin (k + 1) → Fin 5 → ℕ) i (u i)) =
          Fin.cons (h0 (u 0)) (fun i => h i (u i.succ)) := by
        intro u; funext i; induction i using Fin.cases with
        | zero => simp
        | succ i => simp
      rw [e, e, ← hq (fun i => u i.succ) (fun i => v i.succ) (fun i => huv i.succ)]
      have g1 := congrFun (congrFun (hG _ _ (huv 0)) fun i => ⟨h i (u i.succ), b _ _⟩) fun i => ⟨h i (v i.succ), b _ _⟩
      have g2 := congrFun (congrFun (hG 0 1 (by decide)) fun i => ⟨h i (u i.succ), b _ _⟩) fun i => ⟨h i (v i.succ), b _ _⟩
      exact g1.trans g2.symm

theorem prod_ramsey (K Q : Type) [Fintype K] [Fintype Q] : ∃ N, ∀ f : (K → ℕ) → (K → ℕ) → Q,
    ∃ h : K → Fin 5 → ℕ, (∀ i, StrictMono (h i)) ∧ (∀ i j, h i j < N) ∧
      ∃ q, ∀ a b : K → Fin 5, (∀ i, a i < b i) → f (fun i => h i (a i)) (fun i => h i (b i)) = q := by
  classical
  let e := Fintype.equivFin K
  obtain ⟨N, hN⟩ := prod_ramsey_fin (Fintype.card K) Q
  refine ⟨N, fun f => ?_⟩
  obtain ⟨h, m, b, q, hq⟩ := hN fun a b => f (a ∘ e) (b ∘ e)
  refine ⟨fun i => h (e i), fun i => m _, fun i => b _, q, fun u v huv => ?_⟩
  have := hq (u ∘ e.symm) (v ∘ e.symm) (fun i => huv _)
  simpa [Function.comp_def] using this

/-! ### Types of pairs -/
section Types
variable {m : ℕ}

/-- A type: for each coordinate the sign of the difference (`true` for `+`). Coordinates: two blocks of size `m`. -/
abbrev Ty (m : ℕ) := Fin m ⊕ Fin m → Bool
def neg (s : Ty m) : Ty m := fun i => !s i
/-- Pairs of this type are edges: the type is constant on a block. -/
def AdjT (s : Ty m) : Prop :=
  ((∀ i, s (.inl i) = true) ∨ ∀ i, s (.inl i) = false) ∨ ((∀ i, s (.inr i) = true) ∨ ∀ i, s (.inr i) = false)
def typ (p : Fin m ⊕ Fin m → Fin 5 → Fin 5) (a b : Fin 5) : Ty m := fun i => decide (p i a < p i b)

/-- No system of coordinate orders gives an induced 5-cycle in one class. -/
def NoC5 {C : Type} (q : Ty m → C) : Prop := ∀ p : Fin m ⊕ Fin m → Fin 5 → Fin 5, (∀ i, Function.Injective (p i)) → ∀ κ,
  (∀ t : Fin 5, AdjT (typ p t (t + 1)) ∧ q (typ p t (t + 1)) = κ) → ∃ t : Fin 5, AdjT (typ p t (t + 2)) ∧ q (typ p t (t + 2)) = κ

def NC (σ : Fin m → Bool) : Prop := (∃ i, σ i = true) ∧ ∃ i, σ i = false
def one : Fin m → Bool := fun _ => true

theorem adj_neg {s : Ty m} : AdjT (neg s) ↔ AdjT s := by
  simp only [AdjT, neg, Bool.not_eq_true', Bool.not_eq_false']; tauto

theorem typ_swap {p : Fin m ⊕ Fin m → Fin 5 → Fin 5} (hp : ∀ i, Function.Injective (p i)) {a b : Fin 5} (h : a ≠ b) :
    typ p b a = neg (typ p a b) := by
  funext i
  have := (hp i).ne h
  simp only [typ, neg, ← decide_not, decide_eq_decide]; omega

theorem not_adj {s : Ty m} (h1 : NC fun i => s (.inl i)) (h2 : NC fun i => s (.inr i)) : ¬ AdjT s := by
  obtain ⟨⟨i, hi⟩, i', hi'⟩ := h1
  obtain ⟨⟨j, hj⟩, j', hj'⟩ := h2
  rintro ((h | h) | (h | h))
  · simp [h i'] at hi'
  · simp [h i] at hi
  · simp [h j'] at hj'
  · simp [h j] at hj

theorem adj_one_right (σ : Fin m → Bool) : AdjT (Sum.elim σ one : Ty m) := Or.inr (Or.inl fun _ => rfl)
theorem adj_one_left (τ : Fin m → Bool) : AdjT (Sum.elim one τ : Ty m) := Or.inl (Or.inl fun _ => rfl)

variable {C : Type} {q : Ty m → C}

/-- If all edges of the cycle are of class `κ`, one of the five other pairs is. Edges may be given in either direction. -/
theorem NoC5.use (hq : NoC5 q) (hs : ∀ s, q (neg s) = q s) (p : Fin m ⊕ Fin m → Fin 5 → Fin 5) (hp : ∀ i, Function.Injective (p i)) (κ : C)
    {s01 s12 s32 s34 s04 : Ty m} (e1 : typ p 0 1 = s01) (e2 : typ p 1 2 = s12) (e3 : typ p 3 2 = s32) (e4 : typ p 3 4 = s34) (e5 : typ p 0 4 = s04)
    (a1 : AdjT s01 ∧ q s01 = κ) (a2 : AdjT s12 ∧ q s12 = κ) (a3 : AdjT s32 ∧ q s32 = κ) (a4 : AdjT s34 ∧ q s34 = κ) (a5 : AdjT s04 ∧ q s04 = κ) :
    ∃ t : Fin 5, AdjT (typ p t (t + 2)) ∧ q (typ p t (t + 2)) = κ := by
  refine hq p hp κ fun t => ?_
  fin_cases t
  · show AdjT (typ p 0 1) ∧ q (typ p 0 1) = κ; rw [e1]; exact a1
  · show AdjT (typ p 1 2) ∧ q (typ p 1 2) = κ; rw [e2]; exact a2
  · show AdjT (typ p 2 3) ∧ q (typ p 2 3) = κ; rw [typ_swap hp (show (3 : Fin 5) ≠ 2 by decide), adj_neg, hs, e3]; exact a3
  · show AdjT (typ p 3 4) ∧ q (typ p 3 4) = κ; rw [e4]; exact a4
  · show AdjT (typ p 4 0) ∧ q (typ p 4 0) = κ; rw [typ_swap hp (show (0 : Fin 5) ≠ 4 by decide), adj_neg, hs, e5]; exact a5

def mixI : Bool → Fin 5 → Fin 5 | true => ![1,3,4,0,2] | false => ![3,0,1,4,2]
def mixJ : Bool → Fin 5 → Fin 5 | true => ![0,1,4,2,3] | false => ![2,4,1,0,3]

theorem mix (hq : NoC5 q) (hs : ∀ s, q (neg s) = q s) {σ τ : Fin m → Bool} (hσ : NC σ) (hτ : NC τ) :
    q (Sum.elim σ one) ≠ q (Sum.elim one τ) := by
  intro h
  let p : Fin m ⊕ Fin m → Fin 5 → Fin 5 := Sum.elim (fun i => mixI (σ i)) (fun j => mixJ (τ j))
  have hp : ∀ i, Function.Injective (p i) := by
    rintro (i | j)
    · show Function.Injective (mixI (σ i)); cases σ i <;> decide
    · show Function.Injective (mixJ (τ j)); cases τ j <;> decide
  have ev : ∀ a b (f g : Bool → Bool), (∀ x, decide (mixI x a < mixI x b) = f x) → (∀ x, decide (mixJ x a < mixJ x b) = g x) →
      typ p a b = Sum.elim (fun i => f (σ i)) (fun j => g (τ j)) := by
    intro a b f g h1 h2; funext i; rcases i with i | j
    · exact h1 _
    · exact h2 _
  obtain ⟨t, ht, -⟩ := hq.use hs p hp (q (Sum.elim σ one))
    (ev 0 1 (fun x => x) (fun _ => true) (by decide) (by decide)) (ev 1 2 (fun _ => true) (fun x => x) (by decide) (by decide))
    (ev 3 2 (fun x => x) (fun _ => true) (by decide) (by decide)) (ev 3 4 (fun x => x) (fun _ => true) (by decide) (by decide))
    (ev 0 4 (fun x => x) (fun _ => true) (by decide) (by decide))
    ⟨adj_one_right σ, rfl⟩ ⟨adj_one_left τ, h.symm⟩ ⟨adj_one_right σ, rfl⟩ ⟨adj_one_right σ, rfl⟩ ⟨adj_one_right σ, rfl⟩
  revert ht
  have nc : ∀ (f : Bool → Bool) (ρ : Fin m → Bool), f true ≠ f false → NC ρ → NC fun i => f (ρ i) := by
    rintro f ρ hf ⟨⟨i, hi⟩, j, hj⟩
    cases h1 : f true <;> cases h2 : f false
    · exact absurd (h1.trans h2.symm) hf
    · exact ⟨⟨j, (congrArg f hj).trans h2⟩, i, (congrArg f hi).trans h1⟩
    · exact ⟨⟨i, (congrArg f hi).trans h1⟩, j, (congrArg f hj).trans h2⟩
    · exact absurd (h1.trans h2.symm) hf
  have hI : ∀ t : Fin 5, decide (mixI true t < mixI true (t + 2)) ≠ decide (mixI false t < mixI false (t + 2)) := by decide
  have hJ : ∀ t : Fin 5, decide (mixJ true t < mixJ true (t + 2)) ≠ decide (mixJ false t < mixJ false (t + 2)) := by decide
  exact not_adj (nc (fun x => decide (mixI x t < mixI x (t + 2))) σ (hI t) hσ) (nc (fun x => decide (mixJ x t < mixJ x (t + 2))) τ (hJ t) hτ)

def boxI : Bool → Bool → Bool → Fin 5 → Fin 5
  | true, true, _ => ![1,2,3,0,4]
  | true, false, true => ![1,3,2,0,4]
  | true, false, false => ![2,3,1,0,4]
  | false, false, _ => ![3,2,1,4,0]
  | false, true, false => ![3,1,2,4,0]
  | false, true, true => ![2,1,3,4,0]
def boxJ : Bool → Fin 5 → Fin 5 | true => ![1,3,4,0,2] | false => ![0,1,3,2,4]

theorem box (hq : NoC5 q) (hs : ∀ s, q (neg s) = q s) (hm : 2 ≤ m) {σ τ ρ : Fin m → Bool} (hσ : NC σ)
    (h : q (Sum.elim τ one) = q (Sum.elim σ one)) (hρ : ∀ i, σ i = τ i → ρ i = σ i) : q (Sum.elim ρ one) = q (Sum.elim σ one) := by
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨1, by omega⟩
  let p : Fin m ⊕ Fin m → Fin 5 → Fin 5 := Sum.elim (fun i => boxI (σ i) (τ i) (ρ i)) (fun j => boxJ (decide (j = j0)))
  have hp : ∀ i, Function.Injective (p i) := by
    rintro (i | j)
    · show Function.Injective (boxI (σ i) (τ i) (ρ i)); cases σ i <;> cases τ i <;> cases ρ i <;> decide
    · show Function.Injective (boxJ (decide (j = j0))); cases decide (j = j0) <;> decide
  have ev : ∀ a b (f : Bool → Bool → Bool → Bool) , (∀ x y z, (x = y → z = x) → decide (boxI x y z a < boxI x y z b) = f x y z) →
      (∀ x, decide (boxJ x a < boxJ x b) = true) → typ p a b = Sum.elim (fun i => f (σ i) (τ i) (ρ i)) one := by
    intro a b f h1 h2; funext i; rcases i with i | j
    · exact h1 _ _ _ (hρ i)
    · exact h2 _
  have e02 := ev 0 2 (fun _ _ z => z) (by decide) (by decide)
  obtain ⟨t, ht, ht2⟩ := hq.use hs p hp (q (Sum.elim σ one))
    (ev 0 1 (fun x _ _ => x) (by decide) (by decide)) (ev 1 2 (fun _ y _ => y) (by decide) (by decide))
    (ev 3 2 (fun x _ _ => x) (by decide) (by decide)) (ev 3 4 (fun x _ _ => x) (by decide) (by decide))
    (ev 0 4 (fun x _ _ => x) (by decide) (by decide))
    ⟨adj_one_right σ, rfl⟩ ⟨adj_one_right τ, h⟩ ⟨adj_one_right σ, rfl⟩ ⟨adj_one_right σ, rfl⟩ ⟨adj_one_right σ, rfl⟩
  by_cases h0 : t = 0
  · subst h0
    have : typ p 0 (0 + 2) = Sum.elim ρ one := e02
    rw [this] at ht2; exact ht2
  exfalso
  -- the other pairs are not constant on the second block
  have hJ : ∀ t : Fin 5, t ≠ 0 → decide (boxJ true t < boxJ true (t + 2)) ≠ decide (boxJ false t < boxJ false (t + 2)) := by decide
  have e0 : typ p t (t + 2) (.inr j0) = decide (boxJ true t < boxJ true (t + 2)) := by simp [typ, p]
  have e1 : typ p t (t + 2) (.inr j1) = decide (boxJ false t < boxJ false (t + 2)) := by
    have : j1 ≠ j0 := by simp [j0, j1]
    simp [typ, p, this]
  have hne : typ p t (t + 2) (.inr j0) ≠ typ p t (t + 2) (.inr j1) := by rw [e0, e1]; exact hJ t h0
  have nc : NC fun j => typ p t (t + 2) (.inr j) := by
    cases h1 : typ p t (t + 2) (.inr j0) <;> cases h2 : typ p t (t + 2) (.inr j1)
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨j1, h2⟩, j0, h1⟩
    · exact ⟨⟨j0, h1⟩, j1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  have nc' : NC fun j => !typ p t (t + 2) (.inr j) := by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := nc
    exact ⟨⟨b, congrArg Bool.not hb⟩, a, congrArg Bool.not ha⟩
  rcases ht with (h1 | h1) | (h1 | h1)
  · refine mix hq hs hσ nc (ht2.symm.trans (congrArg q ?_))
    funext i; rcases i with i | j
    · exact h1 i
    · rfl
  · refine mix hq hs hσ nc' (ht2.symm.trans ((hs _).symm.trans (congrArg q ?_)))
    funext i; rcases i with i | j
    · simp [neg, h1 i, one]
    · rfl
  · obtain ⟨-, b, hb⟩ := nc; exact Bool.false_ne_true (hb.symm.trans (h1 b))
  · obtain ⟨⟨a, ha⟩, -⟩ := nc; exact Bool.false_ne_true ((h1 a).symm.trans ha)

/-- Half of the contradiction: the class of the constant type contains some `(σ, 1)`. -/
theorem half {c : ℕ} (hm : m = c + 2) {q : Ty m → Fin (c + 1)} (hq : NoC5 q) (hs : ∀ s, q (neg s) = q s) :
    ∃ σ : Fin m → Bool, NC σ ∧ q (Sum.elim σ one) = q (Sum.elim one one) := by
  let ν : Fin m → Fin m → Bool := fun i j => decide (j ≠ i)
  have hν : ∀ i, NC (ν i) := by
    intro i
    refine ⟨?_, i, by simp [ν]⟩
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simp [ν, hj]⟩
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => q (Sum.elim (ν i) one)) (by simp [hm])
  refine ⟨ν i, hν i, (box hq hs (by omega) (hν i) h.symm (ρ := one) fun l hl => ?_).symm⟩
  by_cases h1 : l = i
  · subst h1; simp [ν, hij] at hl
  · simp [ν, h1, one]

theorem no_colouring {c : ℕ} (hm : m = c + 2) (q : Ty m → Fin (c + 1)) (hq : NoC5 q) (hs : ∀ s, q (neg s) = q s) : False := by
  obtain ⟨σ, h1, h2⟩ := half hm hq hs
  let sw : Ty m → Ty m := fun s i => s i.swap
  have hq' : NoC5 fun s => q (sw s) := by
    intro p hp κ h
    have ad : ∀ s : Ty m, AdjT (sw s) ↔ AdjT s := fun s => by simp only [AdjT, sw, Sum.swap_inl, Sum.swap_inr]; tauto
    obtain ⟨t, a, b⟩ := hq (fun i => p i.swap) (fun i => hp _) κ (fun t => ⟨(ad (typ p t (t + 1))).2 (h t).1, (h t).2⟩)
    exact ⟨t, (ad (typ p t (t + 2))).1 a, b⟩
  obtain ⟨τ, h3, h4⟩ := half hm hq' (fun s => hs (sw s))
  have e1 : sw (Sum.elim τ one) = Sum.elim one τ := by funext i; rcases i with i | i <;> rfl
  have e2 : sw (Sum.elim one one) = Sum.elim one one := by funext i; rcases i with i | i <;> rfl
  simp only [e1, e2] at h4
  exact mix hq hs h1 h3 (h2.trans h4.symm)
end Types

/-! ### The graphs -/

/-- `G` is the comparability graph of a strict partial order. -/
def IsComparability {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ r : V → V → Prop, (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ ∀ x y, G.Adj x y ↔ r x y ∨ r y x

/-- The comparability graph of the order "smaller in all coordinates of `I`". -/
def Comp {K : Type} {N : ℕ} (I : Set K) (hI : I.Nonempty) : SimpleGraph (K → Fin N) where
  Adj x y := (∀ i ∈ I, x i < y i) ∨ ∀ i ∈ I, y i < x i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by obtain ⟨i, hi⟩ := hI; rcases h with h | h <;> exact lt_irrefl _ (h i hi)⟩

theorem comp_isComparability {K : Type} {N : ℕ} (I : Set K) (hI : I.Nonempty) : IsComparability (Comp (N := N) I hI) :=
  ⟨fun x y => ∀ i ∈ I, x i < y i, fun x h => by obtain ⟨i, hi⟩ := hI; exact lt_irrefl _ (h i hi),
    fun x y z h1 h2 i hi => (h1 i hi).trans (h2 i hi), fun x y => Iff.rfl⟩

/-- The graph formed by the edges of `G` with colour `κ`. -/
def Class {V C : Type} (G : SimpleGraph V) (f : Sym2 V → C) (κ : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f s(x, y) = κ
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- Problem 6(e): the perfect chromatic index is not bounded for unions of two perfect graphs. -/
theorem answer_is_no (c : ℕ) : ∃ (V : Type) (_ : Fintype V) (A B : SimpleGraph V), IsComparability A ∧ IsComparability B ∧
    ∀ f : Sym2 V → Fin (c + 1), ∃ κ, Nonempty (SimpleGraph.cycleGraph 5 ↪g Class (A ⊔ B) f κ) := by
  classical
  let m := c + 2
  let K := Fin m ⊕ Fin m
  obtain ⟨N, hN⟩ := prod_ramsey K (Ty m → Fin (c + 1))
  let i0 : Fin m := ⟨0, by omega⟩
  let I : Set K := Set.range Sum.inl
  let J : Set K := Set.range Sum.inr
  have hI : I.Nonempty := ⟨_, i0, rfl⟩
  have hJ : J.Nonempty := ⟨_, i0, rfl⟩
  refine ⟨K → Fin N, inferInstance, Comp I hI, Comp J hJ, comp_isComparability I hI, comp_isComparability J hJ, fun f => ?_⟩
  -- colour of a pair in terms of the lower and upper values and the type
  let g : (K → ℕ) → (K → ℕ) → Ty m → Fin (c + 1) := fun a b s =>
    if h : ∀ i, a i < N ∧ b i < N then
      f s((fun i => if s i then ⟨a i, (h i).1⟩ else ⟨b i, (h i).2⟩), (fun i => if s i then ⟨b i, (h i).2⟩ else ⟨a i, (h i).1⟩)) else 0
  obtain ⟨h, hmono, hb, q, hq⟩ := hN g
  let pt : (K → Fin 5) → K → Fin N := fun u i => ⟨h i (u i), hb _ _⟩
  -- the colour depends only on the type
  have col : ∀ u v : K → Fin 5, (∀ i, u i ≠ v i) → f s(pt u, pt v) = q fun i => decide (u i < v i) := by
    intro u v huv
    have := congrFun (hq (fun i => min (u i) (v i)) (fun i => max (u i) (v i)) (fun i => by
      rcases lt_or_gt_of_ne (huv i) with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h)) fun i => decide (u i < v i)
    rw [← this]
    simp only [g]
    rw [dif_pos (fun i => ⟨hb _ _, hb _ _⟩)]
    congr 2
    · funext i
      rcases lt_or_gt_of_ne (huv i) with h | h
      · simp [pt, h, min_eq_left h.le]
      · simp [pt, not_lt.2 h.le, max_eq_left h.le]
    · funext i
      rcases lt_or_gt_of_ne (huv i) with h | h
      · simp [pt, h, max_eq_right h.le]
      · simp [pt, not_lt.2 h.le, min_eq_right h.le]
  have hs : ∀ s, q (neg s) = q s := by
    intro s
    have e1 := col (fun i => if s i then 0 else 1) (fun i => if s i then 1 else 0) (fun i => by cases s i <;> decide)
    have e2 := col (fun i => if s i then 1 else 0) (fun i => if s i then 0 else 1) (fun i => by cases s i <;> decide)
    rw [Sym2.eq_swap, e1] at e2
    have f1 : (fun i => decide ((if s i then (0 : Fin 5) else 1) < if s i then 1 else 0)) = s := by funext i; cases s i <;> decide
    have f2 : (fun i => decide ((if s i then (1 : Fin 5) else 0) < if s i then 0 else 1)) = neg s := by
      funext i; simp only [neg]; cases s i <;> decide
    rw [f1, f2] at e2; exact e2.symm
  by_contra hno; push Not at hno
  refine no_colouring (m := m) rfl q ?_ hs
  intro p hp κ hedge
  by_contra hnon; push Not at hnon
  refine (hno κ).false ?_
  have hadj : ∀ a b : Fin 5, a ≠ b → ((Comp I hI ⊔ Comp J hJ).Adj (pt fun i => p i a) (pt fun i => p i b) ↔ AdjT (typ p a b)) := by
    intro a b hab
    have lt1 : ∀ i, pt (fun i => p i a) i < pt (fun i => p i b) i ↔ typ p a b i = true := fun i => by
      simp only [pt, typ, decide_eq_true_eq, Fin.mk_lt_mk]; exact (hmono i).lt_iff_lt
    have lt2 : ∀ i, pt (fun i => p i b) i < pt (fun i => p i a) i ↔ typ p a b i = false := fun i => by
      simp only [pt, typ, decide_eq_false_iff_not, Fin.mk_lt_mk]
      rw [(hmono i).lt_iff_lt]; have := (hp i).ne hab; omega
    simp only [SimpleGraph.sup_adj, Comp, I, J, Set.forall_mem_range, lt1, lt2, AdjT]
  have hcl : ∀ a b : Fin 5, a ≠ b → ((Class (Comp I hI ⊔ Comp J hJ) f κ).Adj (pt fun i => p i a) (pt fun i => p i b) ↔
      AdjT (typ p a b) ∧ q (typ p a b) = κ) := by
    intro a b hab
    simp only [Class, hadj a b hab, col _ _ (fun i => (hp i).ne hab)]; rfl
  refine ⟨⟨fun a => pt fun i => p i a, fun a b hab => ?_⟩, ?_⟩
  · have := congrFun hab (.inl i0)
    simp only [pt, Fin.mk.injEq] at this
    exact hp _ ((hmono _).injective this)
  · intro a b
    show (Class (Comp I hI ⊔ Comp J hJ) f κ).Adj (pt fun i => p i a) (pt fun i => p i b) ↔ _
    by_cases hab : a = b
    · subst hab; simp
    have cases5 : ∀ a b : Fin 5, a ≠ b → (b = a + 1 ∨ a = b + 1) ∨ (b = a + 2 ∨ a = b + 2) := by decide
    have c1 : ∀ a : Fin 5, (SimpleGraph.cycleGraph 5).Adj a (a + 1) := by decide
    have c2 : ∀ a : Fin 5, ¬ (SimpleGraph.cycleGraph 5).Adj a (a + 2) := by decide
    have n1 : ∀ a : Fin 5, a ≠ a + 1 := by decide
    have n2 : ∀ a : Fin 5, a ≠ a + 2 := by decide
    rcases cases5 a b hab with (h | h) | (h | h)
    · subst h; exact iff_of_true ((hcl _ _ (n1 a)).2 (hedge a)) (c1 a)
    · subst h; exact iff_of_true ((hcl _ _ (n1 b)).2 (hedge b)).symm (c1 b).symm
    · subst h; exact iff_of_false (fun h => hnon a ((hcl _ _ (n2 a)).1 h).1 ((hcl _ _ (n2 a)).1 h).2) (c2 a)
    · subst h; exact iff_of_false (fun h => hnon b ((hcl _ _ (n2 b)).1 h.symm).1 ((hcl _ _ (n2 b)).1 h.symm).2) (fun h => c2 b h.symm)

#print axioms answer_is_no
end PerfectEdgePartitions
