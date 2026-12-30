module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Vu.PortSupport

@[expose] public section

/-! Scalar sign-window Littlewood–Offord bound and explicit central-binomial
squared decay, for the exact relation density argument toward Vu 11.6.
The multivariate projection and probability estimates remain separate. -/

namespace Vu.StubbornLittlewoodOfford

open Finset Module
open scoped BigOperators
open Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def subsetSum (a : ι → ℝ) (s : Finset ι) : ℝ :=
  2 * (∑ i ∈ s, a i) - ∑ i, a i

def subsetWindow (a : ι → ℝ) (t r : ℝ) : Finset (Finset ι) :=
  univ.filter (fun s => |subsetSum a s - t| ≤ r)

lemma subsetSum_sep (a : ι → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ i, r < a i) {s u : Finset ι} (hsub : s ⊆ u) (hne : s ≠ u) :
    2*r < subsetSum a u - subsetSum a s := by
  have hnon : (u \ s).Nonempty := by
    by_contra! h
    have hem : u \ s = ∅ := h
    exact hne (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp hem))
  obtain ⟨i, hi⟩ := hnon
  have hle : a i ≤ ∑ j ∈ u \ s, a j := by
    simpa using sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hi)
      (fun j _ _ => (lt_of_le_of_lt hr (ha j)).le)
  have heq := sum_sdiff hsub (f := a)
  unfold subsetSum
  linarith [ha i]

lemma subsetWindow_antichain (a : ι → ℝ) (t r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ i, r < a i) : IsAntichain (· ⊆ ·) (subsetWindow a t r : Set (Finset ι)) := by
  intro s hs u hu hne hsub
  have hs' := abs_le.mp ((mem_filter.mp hs).2)
  have hu' := abs_le.mp ((mem_filter.mp hu).2)
  have hsep := subsetSum_sep a r hr ha hsub hne
  linarith

theorem subsetWindow_card_le (a : ι → ℝ) (t r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ i, r < a i) :
    (subsetWindow a t r).card ≤ (Fintype.card ι).choose (Fintype.card ι / 2) :=
  IsAntichain.sperner (subsetWindow_antichain a t r hr ha)

def signVal (b : Bool) : ℝ := if b then 1 else -1

def signSum (a : ι → ℝ) (b : ι → Bool) : ℝ := ∑ i, a i * signVal (b i)

def orientedSet (a : ι → ℝ) (b : ι → Bool) : Finset ι :=
  univ.filter (fun i => (if 0 ≤ a i then b i else !b i) = true)

lemma orientedSet_injective (a : ι → ℝ) : Function.Injective (orientedSet a) := by
  intro b c hbc
  funext i
  have hi : i ∈ orientedSet a b ↔ i ∈ orientedSet a c := by rw [hbc]
  simp only [orientedSet, mem_filter, mem_univ, true_and] at hi
  by_cases ha : 0 ≤ a i
  · simp [ha] at hi
    cases hb : b i <;> cases hc : c i <;> simp [hb, hc] at hi ⊢
  · simp [ha] at hi
    cases hb : b i <;> cases hc : c i <;> simp [hb, hc] at hi ⊢

lemma signSum_eq_subsetSum (a : ι → ℝ) (b : ι → Bool) :
    signSum a b = subsetSum (fun i => |a i|) (orientedSet a b) := by
  unfold signSum subsetSum
  rw [mul_sum]
  have hsum : (∑ x ∈ orientedSet a b, 2 * |a x|) =
      ∑ x : ι, if x ∈ orientedSet a b then 2 * |a x| else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter, inter_comm]
  rw [hsum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ha : 0 ≤ a i
  · cases hb : b i <;> simp [orientedSet, signVal, hb, ha, abs_of_nonneg ha] <;> ring
  · have ha' := le_of_not_ge ha
    cases hb : b i <;> simp [orientedSet, signVal, hb, ha, abs_of_nonpos ha'] <;> ring

def signWindow (a : ι → ℝ) (t r : ℝ) : Finset (ι → Bool) :=
  univ.filter (fun b => |signSum a b - t| ≤ r)

/-- Uniform exact LO count for a window of radius r when every coefficient's
absolute value exceeds r. r=0 includes the standard nonzero-coefficient atom. -/
theorem signWindow_card_le (a : ι → ℝ) (t r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ i, r < |a i|) :
    (signWindow a t r).card ≤ (Fintype.card ι).choose (Fintype.card ι / 2) := by
  have himage : (signWindow a t r).image (orientedSet a) ⊆
      subsetWindow (fun i => |a i|) t r := by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
    rw [signWindow, mem_filter] at hb
    rw [subsetWindow, mem_filter]
    exact ⟨mem_univ _, by rw [← signSum_eq_subsetSum]; exact hb.2⟩
  rw [← card_image_of_injective (signWindow a t r) (orientedSet_injective a)]
  exact (card_le_card himage).trans (subsetWindow_card_le _ t r hr ha)

/-- A simple squared central-binomial upper bound via its ratio recurrence. -/
theorem centralBinom_squared (m : ℕ) :
    (m+1) * (Nat.centralBinom m)^2 ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hrec2 := congrArg (fun x : ℕ => x^2) hrec
    have hpos : 0 < (m+1)^2 := by positivity
    refine Nat.le_of_mul_le_mul_left (c := (m+1)^2) ?_ hpos
    calc
      (m+1)^2 * ((m+1+1) * (Nat.centralBinom (m+1))^2)
          = (m+2) * ((m+1) * Nat.centralBinom (m+1))^2 := by ring
      _ = 4 * (m+2) * (2*m+1)^2 * (Nat.centralBinom m)^2 := by rw [hrec]; ring
      _ ≤ 16 * (m+1)^3 * (Nat.centralBinom m)^2 := by
        exact Nat.mul_le_mul_right _ (by nlinarith :
          4 * (m+2) * (2*m+1)^2 ≤ 16 * (m+1)^3)
      _ = 16 * (m+1)^2 * ((m+1) * (Nat.centralBinom m)^2) := by ring
      _ ≤ 16 * (m+1)^2 * 16^m := by gcongr
      _ = (m+1)^2 * 16^(m+1) := by rw [pow_succ]; ring

lemma choose_middle_even (m : ℕ) :
    (2*m).choose ((2*m)/2) = Nat.centralBinom m := by
  rw [show (2*m)/2=m by omega, Nat.centralBinom_eq_two_mul_choose]

lemma choose_middle_odd_le (m : ℕ) :
    (2*m+1).choose ((2*m+1)/2) ≤ 2 * Nat.centralBinom m := by
  rw [show (2*m+1)/2=m by omega]
  cases m with
  | zero => norm_num [Nat.centralBinom]
  | succ m =>
    rw [Nat.choose_succ_succ' (2*(m+1)) m]
    have h1 := Nat.choose_le_centralBinom m (m+1)
    have h2 := Nat.choose_le_centralBinom (m+1) (m+1)
    omega

theorem centralOddEvenSquared (g : ℕ) :
    (g/2+1) * (g.choose (g/2))^2 ≤ 4^g := by
  let m := g/2
  have hcases : g = 2*m ∨ g = 2*m+1 := by dsimp [m]; omega
  rcases hcases with hg | hg
  · have hg' : g/2 = m := by omega
    rw [hg', hg]
    change (m+1) * ((2*m).choose m)^2 ≤ 4^(2*m)
    rw [← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
    exact centralBinom_squared m
  · have hg' : g/2 = m := by omega
    rw [hg']
    have hc : g.choose m ≤ 2 * Nat.centralBinom m := by
      have hc' := choose_middle_odd_le m
      rw [show (2*m+1)/2=m by omega, ← hg] at hc'
      exact hc'
    calc
      (m+1) * (g.choose m)^2 ≤ (m+1) * (2 * Nat.centralBinom m)^2 := by gcongr
      _ = 4 * ((m+1) * (Nat.centralBinom m)^2) := by ring
      _ ≤ 4 * 16^m := by gcongr; exact centralBinom_squared m
      _ = 4^g := by rw [hg, pow_succ, pow_mul]; norm_num; ring

/-- Explicit squared decay, valid at g=1,2 with equality:
(2 * choose(g,floor(g/2)) / 2^g)^2 ≤ 1/(1+(g-2)/16). -/
theorem centralDensityDecay (g : ℕ) (hg : 0 < g) :
    (16+(g-2))*(2*g.choose (g/2))^2 ≤ 16*4^g := by
  by_cases hlarge : 12 ≤ g
  · have h := centralOddEvenSquared g
    have hcoef : 16+(g-2) ≤ 4*(g/2+1) := by omega
    calc
      (16+(g-2))*(2*g.choose (g/2))^2 ≤ (4*(g/2+1))*(2*g.choose (g/2))^2 := by gcongr
      _ = 16 * ((g/2+1)*(g.choose (g/2))^2) := by ring
      _ ≤ 16 * 4^g := by gcongr
  · interval_cases g <;> norm_num [Nat.choose] at *


/-- Conditioning on every small coefficient preserves the scalar LO bound on
large coefficients. No probability-space formalization is needed. -/
theorem signWindow_card_partial (a : ι → ℝ) (t r : ℝ) (hr : 0 ≤ r)
    (p : ι → Prop) [DecidablePred p] (ha : ∀ i, p i → r < |a i|) :
    (signWindow a t r).card ≤
      2^(Fintype.card ι - Fintype.card {i // p i}) *
      (Fintype.card {i // p i}).choose (Fintype.card {i // p i} / 2) := by
  let Q := {i : ι // ¬p i}
  let P := {i : ι // p i}
  let rest : (ι → Bool) → (Q → Bool) := fun b i => b i.1
  let core : (ι → Bool) → (P → Bool) := fun b i => b i.1
  let K := (Fintype.card P).choose (Fintype.card P / 2)
  have hfiber : ∀ c : Q → Bool, ((signWindow a t r).filter (fun b => rest b = c)).card ≤ K := by
    intro c
    let xc : ℝ := signSum (fun i : Q => a i.1) c
    have hi : ((signWindow a t r).filter (fun b => rest b = c)).card ≤
        (signWindow (fun i : P => a i.1) (t-xc) r).card := by
      apply card_le_card_of_injOn core
      · intro b hb
        obtain ⟨hbw, hbc⟩ := mem_filter.mp hb
        have hsum : signSum (fun i : P => a i.1) (core b) +
            signSum (fun i : Q => a i.1) (rest b) = signSum a b := by
          exact Fintype.sum_subtype_add_sum_subtype p (fun i => a i * signVal (b i))
        rw [hbc] at hsum
        change signSum (fun i : P => a i.1) (core b) + xc = signSum a b at hsum
        have hh : signSum (fun i : P => a i.1) (core b) - (t-xc) = signSum a b - t := by linarith
        change core b ∈ signWindow (fun i : P => a i.1) (t-xc) r
        simp only [signWindow, mem_filter, mem_univ, true_and] at hbw ⊢
        simpa only [hh] using hbw
      · intro b hb b' hb' heq
        have hrest : rest b = rest b' :=
          (mem_filter.mp hb).2.trans (mem_filter.mp hb').2.symm
        funext i
        by_cases hpi : p i
        · exact congrFun heq ⟨i,hpi⟩
        · exact congrFun hrest ⟨i,hpi⟩
    exact hi.trans (signWindow_card_le _ _ r hr (fun i => ha i.1 i.2))
  calc
    (signWindow a t r).card = ∑ c : Q → Bool,
        ((signWindow a t r).filter (fun b => rest b = c)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : Q → Bool, K := sum_le_sum (fun c _ => hfiber c)
    _ = 2^(Fintype.card ι - Fintype.card {i // p i}) *
          (Fintype.card {i // p i}).choose (Fintype.card {i // p i} / 2) := by
      simp [K, Q, P, Fintype.card_fun, Fintype.card_subtype_compl]

/-- Density ≥2^-u forces at most 2·4^u coefficients larger than the interval
radius, in the exact integer cardinality form used for dense relation sets. -/
theorem largeCoeff_count_of_dense (a : ι → ℝ) (t r : ℝ) (hr : 0 ≤ r)
    (p : ι → Prop) [DecidablePred p] (ha : ∀ i, p i → r < |a i|)
    (u : ℕ) (hdense : 2^(Fintype.card ι) ≤ 2^u * (signWindow a t r).card) :
    Fintype.card {i // p i} ≤ 2*4^u := by
  let m := Fintype.card {i // p i}
  let n := Fintype.card ι
  have hmn : m ≤ n := Fintype.card_subtype_le p
  have hpart := signWindow_card_partial a t r hr p ha
  change (signWindow a t r).card ≤ 2^(n-m) * m.choose (m/2) at hpart
  have hd : 2^n ≤ 2^u * (2^(n-m) * m.choose (m/2)) :=
    hdense.trans (Nat.mul_le_mul_left _ hpart)
  have hn : n = (n-m)+m := (Nat.sub_add_cancel hmn).symm
  have hm : 2^m ≤ 2^u * m.choose (m/2) := by
    refine Nat.le_of_mul_le_mul_left (c := 2^(n-m)) ?_ (by positivity)
    calc
      2^(n-m) * 2^m = 2^n := by rw [← pow_add, ← hn]
      _ ≤ 2^u * (2^(n-m) * m.choose (m/2)) := hd
      _ = 2^(n-m) * (2^u * m.choose (m/2)) := by ring
  have hsq : 4^m ≤ 4^u * (m.choose (m/2))^2 := by
    have h := Nat.pow_le_pow_left hm 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm u 2] at h
    simpa [pow_mul] using h
  have h := centralOddEvenSquared m
  have hbound : m/2+1 ≤ 4^u := by
    refine Nat.le_of_mul_le_mul_left (c := 4^m) ?_ (by positivity)
    calc
      4^m * (m/2+1) ≤ (4^u * (m.choose (m/2))^2) * (m/2+1) :=
        Nat.mul_le_mul_right _ hsq
      _ = 4^u * ((m/2+1) * (m.choose (m/2))^2) := by ring
      _ ≤ 4^u * 4^m := Nat.mul_le_mul_left _ h
      _ = 4^m * 4^u := by ring
  change m ≤ 2*4^u
  omega


def signKernel {d : ℕ} (a : Fin d → ι → ℝ) : Finset (ι → Bool) :=
  univ.filter (fun b => ∀ j, signSum (a j) b = 0)

noncomputable def groupSize {d : ℕ} (g : ι → Fin d) (j : Fin d) : ℕ :=
  Fintype.card {i // g i = j}

universe u

/-- If the last nonzero row of column i is g i, then each row imposes a
one-dimensional sign-concentration bound on its own group, independently of
later-group signs. The count factorizes as an upper bound without claiming
independence of the row equations. -/
theorem triangular_count (d : ℕ) : ∀ {α : Type u} [Fintype α] [DecidableEq α]
    (a : Fin d → α → ℝ) (g : α → Fin d),
    (∀ j i, g i < j → a j i = 0) → (∀ i, a (g i) i ≠ 0) →
    (signKernel a).card ≤ ∏ j : Fin d, (groupSize g j).choose (groupSize g j / 2) := by
  induction d with
  | zero =>
    intro α _ _ a g _ _
    haveI : IsEmpty α := ⟨fun i => Fin.elim0 (g i)⟩
    calc
      (signKernel a).card ≤ Fintype.card (α → Bool) := card_le_univ _
      _ = ∏ j : Fin 0, (groupSize g j).choose (groupSize g j / 2) := by
        simp [Fintype.card_fun, Fintype.card_eq_zero]
  | succ d ih =>
    intro α _ _ a g hzero hnon
    let p : α → Prop := fun i => g i = 0
    let Q := {i : α // ¬ p i}
    let P := {i : α // p i}
    let rest : (α → Bool) → (Q → Bool) := fun b i => b i.1
    let core : (α → Bool) → (P → Bool) := fun b i => b i.1
    let g' : Q → Fin d := fun i => (g i.1).pred i.2
    let a' : Fin d → Q → ℝ := fun j i => a j.succ i.1
    have hgsucc (i : Q) : (g' i).succ = g i.1 := Fin.succ_pred _ _
    have hzero' : ∀ j i, g' i < j → a' j i = 0 := by
      intro j i h
      apply hzero
      rw [← hgsucc i]
      exact Fin.succ_lt_succ_iff.mpr h
    have hnon' : ∀ i, a' (g' i) i ≠ 0 := by
      intro i
      change a (g' i).succ i.1 ≠ 0
      rw [hgsucc]
      exact hnon i.1
    have hsum (b : α → Bool) (j : Fin (d+1)) :
        signSum (fun i : P => a j i.1) (core b) +
        signSum (fun i : Q => a j i.1) (rest b) = signSum (a j) b :=
      Fintype.sum_subtype_add_sum_subtype p (fun i => a j i * signVal (b i))
    have hrest : ∀ b ∈ signKernel a, rest b ∈ signKernel a' := by
      intro b hb
      simp only [signKernel, mem_filter, mem_univ, true_and] at hb ⊢
      intro j
      have hz : signSum (fun i : P => a j.succ i.1) (core b) = 0 := by
        unfold signSum
        apply sum_eq_zero
        intro i _
        have hi : g i.1 = 0 := i.2
        have hval : a j.succ i.1 = 0 := hzero j.succ i.1 (by rw [hi]; exact Fin.succ_pos j)
        simp [hval]
      change signSum (fun i : Q => a j.succ i.1) (rest b) = 0
      have hs := hsum b j.succ
      rw [hz, zero_add, hb j.succ] at hs
      exact hs
    let K0 := (Fintype.card P).choose (Fintype.card P / 2)
    have hfiber : ∀ c : Q → Bool,
        ((signKernel a).filter (fun b => rest b = c)).card ≤ K0 := by
      intro c
      let xc := signSum (fun i : Q => a 0 i.1) c
      have hfi : ((signKernel a).filter (fun b => rest b = c)).card ≤
          (signWindow (fun i : P => a 0 i.1) (-xc) 0).card := by
        apply card_le_card_of_injOn core
        · intro b hb
          obtain ⟨hbker, hbc⟩ := mem_filter.mp hb
          simp only [signKernel, mem_filter, mem_univ, true_and] at hbker
          have hs := hsum b 0
          rw [hbc, hbker 0] at hs
          change signSum (fun i : P => a 0 i.1) (core b) + xc = 0 at hs
          change core b ∈ signWindow (fun i : P => a 0 i.1) (-xc) 0
          simp only [signWindow, mem_filter, mem_univ, true_and]
          have hval : signSum (fun i : P => a 0 i.1) (core b) - -xc = 0 := by linarith
          simpa using hs
        · intro b hb b' hb' heq
          have hrc : rest b = rest b' :=
            (mem_filter.mp hb).2.trans (mem_filter.mp hb').2.symm
          funext i
          by_cases hi : p i
          · exact congrFun heq ⟨i,hi⟩
          · exact congrFun hrc ⟨i,hi⟩
      apply hfi.trans
      apply signWindow_card_le _ _ _ (by norm_num)
      intro i
      apply abs_pos.mpr
      have hn := hnon i.1
      have hi : g i.1 = 0 := i.2
      simpa [hi] using hn
    have hgsize (j : Fin d) : groupSize g' j = groupSize g j.succ := by
      apply Fintype.card_congr
      refine
        { toFun := fun i => ⟨i.1.1, (hgsucc i.1).symm.trans (congrArg Fin.succ i.2)⟩
          invFun := fun i => ⟨⟨i.1, ?_⟩, ?_⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      · intro hp
        have hp' : g i.1 = 0 := hp
        exact Fin.succ_ne_zero j (i.2.symm.trans hp')
      · apply Fin.succ_injective _
        exact (hgsucc _).trans i.2
    calc
      (signKernel a).card = ∑ c ∈ signKernel a',
          ((signKernel a).filter (fun b => rest b = c)).card :=
        card_eq_sum_card_fiberwise hrest
      _ ≤ ∑ _c ∈ signKernel a', K0 := sum_le_sum (fun c _ => hfiber c)
      _ = (signKernel a').card * K0 := by simp
      _ ≤ (∏ j : Fin d, (groupSize g' j).choose (groupSize g' j / 2)) * K0 :=
        Nat.mul_le_mul_right _ (ih a' g' hzero' hnon')
      _ = ∏ j : Fin (d+1), (groupSize g j).choose (groupSize g j / 2) := by
        rw [Fin.prod_univ_succ, mul_comm]
        change K0 * (∏ j : Fin d, (groupSize g' j).choose (groupSize g' j / 2)) =
          K0 * ∏ j : Fin d, (groupSize g j.succ).choose (groupSize g j.succ / 2)
        simp [hgsize]


lemma sixteen_pow_le_prod {α : Type*} (s : Finset α) (x : α → ℕ) :
    16^s.card ≤ ∏ j ∈ s, (16+x j) := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_add_right _ _)

lemma sixteen_pow_sum_le_prod {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℕ) :
    16^s.card * (∑ j ∈ s, x j) ≤ 16 * ∏ j ∈ s, (16+x j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj, sum_insert hj, prod_insert hj, pow_succ]
    calc
      16^s.card*16 * (x j + ∑ i ∈ s, x i) =
          (16*x j)*16^s.card + 16*(16^s.card*(∑ i ∈ s, x i)) := by ring
      _ ≤ (16*x j)*(∏ i ∈ s, (16+x i)) + 16*(16*(∏ i ∈ s, (16+x i))) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (sixteen_pow_le_prod s x))
          (Nat.mul_le_mul_left _ ih)
      _ = 16*((16+x j)*(∏ i ∈ s, (16+x i))) := by ring

/-- Multiplicative density loss for a partition into nonempty triangular groups. -/
theorem group_density_control (d : ℕ) (m : Fin d → ℕ) (hm : ∀ j, 0 < m j) (u : ℕ)
    (hdense : 2^((∑ j, m j)-d) ≤ 2^u * (∏ j, (m j).choose (m j/2))) :
    (∑ j, m j) ≤ 2*d + 16*4^u := by
  let n := ∑ j, m j
  let C := fun j : Fin d => (m j).choose (m j/2)
  let x := fun j : Fin d => m j-2
  have hdn : d ≤ n := by
    calc
      d = ∑ _j : Fin d, 1 := by simp
      _ ≤ ∑ j, m j := sum_le_sum (fun j _ => hm j)
  have hmul : 2^n ≤ 2^u * (∏ j : Fin d, 2*C j) := by
    rw [prod_mul_distrib]
    simp only [prod_const, card_univ, Fintype.card_fin]
    calc
      2^n = 2^d * 2^(n-d) := by rw [← pow_add, Nat.add_sub_of_le hdn]
      _ ≤ 2^d * (2^u * (∏ j, C j)) := Nat.mul_le_mul_left _ hdense
      _ = 2^u * (2^d * (∏ j, C j)) := by ring
  have hsq : 4^n ≤ 4^u * (∏ j : Fin d, (2*C j)^2) := by
    have h := Nat.pow_le_pow_left hmul 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm u 2, pow_mul, pow_mul, ← prod_pow] at h
    norm_num at h
    exact h
  have hprod : (∏ j : Fin d, (16+x j)) * (∏ j : Fin d, (2*C j)^2) ≤ 16^d * 4^n := by
    calc
      (∏ j : Fin d, (16+x j)) * (∏ j : Fin d, (2*C j)^2) =
          ∏ j : Fin d, (16+x j)*(2*C j)^2 := by rw [prod_mul_distrib]
      _ ≤ ∏ j : Fin d, 16*4^(m j) := by
        exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => centralDensityDecay (m j) (hm j))
      _ = 16^d * 4^n := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]
  have hP : (∏ j : Fin d, (16+x j)) ≤ 4^u * 16^d := by
    refine Nat.le_of_mul_le_mul_right (c := 4^n) ?_ (by positivity)
    calc
      (∏ j : Fin d, (16+x j)) * 4^n ≤ (∏ j : Fin d, (16+x j)) *
          (4^u * (∏ j : Fin d, (2*C j)^2)) := Nat.mul_le_mul_left _ hsq
      _ = 4^u * ((∏ j : Fin d, (16+x j)) * (∏ j : Fin d, (2*C j)^2)) := by ring
      _ ≤ 4^u * (16^d * 4^n) := Nat.mul_le_mul_left _ hprod
      _ = (4^u * 16^d) * 4^n := by ring
  have hsum : (∑ j : Fin d, x j) ≤ 16*4^u := by
    refine Nat.le_of_mul_le_mul_left (c := 16^d) ?_ (by positivity)
    calc
      16^d * (∑ j : Fin d, x j) ≤ 16*(∏ j : Fin d, (16+x j)) := by
        simpa using sixteen_pow_sum_le_prod (univ : Finset (Fin d)) x
      _ ≤ 16*(4^u*16^d) := Nat.mul_le_mul_left _ hP
      _ = 16^d*(16*4^u) := by ring
  calc
    (∑ j, m j) ≤ ∑ j : Fin d, (2+x j) := sum_le_sum (fun j _ => by dsimp [x]; omega)
    _ = 2*d + ∑ j : Fin d, x j := by simp [sum_add_distrib, mul_comm]
    _ ≤ 2*d + 16*4^u := Nat.add_le_add_left hsum _

lemma sum_groupSize {d : ℕ} (g : ι → Fin d) :
    (∑ j, groupSize g j) = Fintype.card ι := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset ι))
    (t := (univ : Finset (Fin d))) (f := g) (fun _ _ => mem_univ _)
  simp only [card_univ] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  exact Fintype.card_subtype _

/-- Explicit codimension lower bound for the last-nonzero-row model. -/
theorem triangular_density_bound {d : ℕ} (a : Fin d → ι → ℝ) (g : ι → Fin d)
    (hzero : ∀ j i, g i < j → a j i = 0) (hnon : ∀ i, a (g i) i ≠ 0)
    (hgroups : ∀ j, 0 < groupSize g j) (u : ℕ)
    (hdense : 2^(Fintype.card ι-d) ≤ 2^u * (signKernel a).card) :
    Fintype.card ι ≤ 2*d + 16*4^u := by
  have hc := triangular_count d a g hzero hnon
  have hsum := sum_groupSize g
  rw [← hsum]
  apply group_density_control d (groupSize g) hgroups u
  rw [hsum]
  exact hdense.trans (Nat.mul_le_mul_left _ hc)


def signVector (b : ι → Bool) : ι → ℝ := fun i => signVal (b i)

def cubeSection (U : Submodule ℝ (ι → ℝ)) : Finset (ι → Bool) :=
  univ.filter (fun b => signVector b ∈ U)

/-- Dense real subspaces containing no coordinate vector must have large
codimension. This includes the quotient/pivot construction, not just a
hypothetical triangular presentation. -/
theorem noAxis_density_bound (U : Submodule ℝ (ι → ℝ))
    (haxis : ∀ i, Pi.basisFun ℝ ι i ∉ U) (u : ℕ)
    (hdense : 2^(Module.finrank ℝ U) ≤ 2^u * (cubeSection U).card) :
    Fintype.card ι ≤ 2*(Module.finrank ℝ ((ι → ℝ) ⧸ U)) + 16*4^u := by
  classical
  let e := Pi.basisFun ℝ ι
  let v : ι → ((ι → ℝ) ⧸ U) := fun i => U.mkQ (e i)
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    have hmap := congrArg (Submodule.map U.mkQ) e.span_eq
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr U.mkQ_surjective] at hmap
    convert hmap using 2
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i, ⟨i,rfl⟩, rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  let b0 := Basis.ofSpan hspan.ge
  let d := Module.finrank ℝ ((ι → ℝ) ⧸ U)
  have hreindex {I : Type _} (b : Basis I ℝ ((ι → ℝ) ⧸ U)) :
      ∃ B : Basis (Fin d) ℝ ((ι → ℝ) ⧸ U), Set.range B = Set.range b := by
    letI := Module.Finite.finite_basis b
    letI := Fintype.ofFinite I
    exact ⟨b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm),
      Basis.range_reindex _ _⟩
  obtain ⟨B,hBrange⟩ := hreindex b0
  have hB : ∀ j, ∃ i, v i = B j := by
    intro j
    have hB0 : Set.range B ⊆ Set.range v := by
      rw [hBrange]
      exact Basis.ofSpan_subset hspan.ge
    exact hB0 ⟨j,rfl⟩
  let a : Fin d → ι → ℝ := fun j i => B.repr (v i) j
  have hcol : ∀ i, (univ.filter (fun j : Fin d => a j i ≠ 0)).Nonempty := by
    intro i
    by_contra hem
    have hall : B.repr (v i) = 0 := by
      ext j
      by_contra hnon
      exact hem ⟨j,mem_filter.mpr ⟨mem_univ _,hnon⟩⟩
    have hv : v i = 0 := by
      apply B.repr.injective
      simpa using hall
    apply haxis i
    rw [← U.ker_mkQ, LinearMap.mem_ker]
    exact hv
  let g : ι → Fin d := fun i => (univ.filter (fun j : Fin d => a j i ≠ 0)).max' (hcol i)
  have hnon : ∀ i, a (g i) i ≠ 0 := fun i => (mem_filter.mp (max'_mem _ (hcol i))).2
  have hzero : ∀ j i, g i < j → a j i = 0 := by
    intro j i hlt
    by_contra hne
    have hle : j ≤ g i := le_max' (univ.filter (fun j : Fin d => a j i ≠ 0)) j (mem_filter.mpr ⟨mem_univ _,hne⟩)
    exact (not_lt_of_ge hle) hlt
  have hgroups : ∀ j, 0 < groupSize g j := by
    intro j
    obtain ⟨i,hi⟩ := hB j
    have ha : a (g i) i ≠ 0 := hnon i
    change B.repr (v i) (g i) ≠ 0 at ha
    rw [hi, Basis.repr_self] at ha
    have hg : g i = j := by
      by_contra hne
      apply ha
      simp [Finsupp.single_apply, hne, Ne.symm hne]
    change 0 < Fintype.card {i // g i = j}
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hg⟩⟩
  have hkernel : signKernel a = cubeSection U := by
    ext b
    simp only [signKernel, cubeSection, mem_filter, mem_univ, true_and]
    have hr (j : Fin d) : signSum (a j) b = B.repr (U.mkQ (signVector b)) j := by
      have hvec : signVector b = ∑ i : ι, signVal (b i) • e i := by
        have he := e.sum_repr (signVector b)
        simp only [e, Pi.basisFun_repr, signVector] at he
        exact he.symm
      rw [hvec, map_sum, map_sum, Finsupp.finset_sum_apply]
      unfold signSum
      apply sum_congr rfl
      intro i _
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, a, v]
      ring
    constructor
    · intro hb
      rw [← U.ker_mkQ, LinearMap.mem_ker]
      apply B.repr.injective
      ext j
      rw [← hr, hb, map_zero, Finsupp.zero_apply]
    · intro hb j
      rw [← U.ker_mkQ, LinearMap.mem_ker] at hb
      rw [hr, hb, map_zero, Finsupp.zero_apply]
  have hdim : Fintype.card ι-d = Module.finrank ℝ U := by
    have h := U.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    change d + Module.finrank ℝ U = Fintype.card ι at h
    omega
  apply triangular_density_bound a g hzero hnon hgroups u
  rw [hdim, hkernel]
  exact hdense

#print axioms noAxis_density_bound
#print axioms group_density_control
#print axioms triangular_density_bound
#print axioms triangular_count
#print axioms signWindow_card_partial
#print axioms largeCoeff_count_of_dense
#print axioms signWindow_card_le
#print axioms centralDensityDecay

end
end Vu.StubbornLittlewoodOfford
