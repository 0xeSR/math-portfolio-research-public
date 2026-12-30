import Mathlib

/-!
# Double Schubert positivity for the inhomogeneous TASEP on a ring (Kim–Williams, Problem 11.3)

**Theorem** `double_schubert_positivity`: for every state of the ring with `n` sites (encoded by its moves, `Moves n m r`), the weight
`F_w = ψ_w / η_w`, given by Defant's explicit formula (`Fw`), is a sum with positive integer coefficients of products of jump rates
`x_p + u_k` (`p + k ≤ n`) and double Schubert polynomials `𝔖_τ(x; -u)`.

**Hypotheses** (standard geometry, stated as structures, never as axioms):
* `MultidegreeTheory`: classes of torus-stable subvarieties of a vector space: the section with a coordinate hyperplane
  (`contained`, `cut`), the product with an affine space (`cylinder`), the classes of matrix Schubert varieties (`schubert`);
* `ProjectionFormula`: `F_w` is a positive multiple of the class of the variety `M_w`.

**Proved here**: `M_w` is irreducible (`Mw_irred`, by a polynomial parametrization) and stable under pairs of triangular matrices
(`Mw_stable`); the group maps irreducible components to themselves (`comp_stable`); the coefficient 1 in `F_w` (`coeff_Fw`), so the
class of `M_w` is `F_w` (`class_eq`); only jump rates occur (`Aw_rates`); the cutting argument (`pos_of_stable`).

Not part of this file: that `Fw` is the stationary weight divided by `η_w` (Defant, arXiv:2612.35056, Prop. 3.1, formalized there).

Points are functions `φ : ℕ × ℕ × ℕ → ℂ`; `φ (p, i, k)` is the value of the linear form `φ_p` on the vector `z^i e_k`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace TasepCut

abbrev Idx := ℕ × ℕ × ℕ
abbrev Pt := Idx → ℂ
/-- polynomials in `x_1, x_2, …` (`inl`) and `u_1, u_2, …` (`inr`) -/
abbrev Poly := MvPolynomial (ℕ ⊕ ℕ) ℤ

/-! ## Library lemmas in the form used below -/

lemma single_apply_old {α N : Type*} [DecidableEq α] [Zero N] (a a' : α) (b : N) : Finsupp.single a b a' = if a = a' then b else 0 := by
  rw [Finsupp.single_apply]; simp only [eq_comm]
lemma coeff_one_old {σ R : Type*} [DecidableEq σ] [CommSemiring R] (m : σ →₀ ℕ) : (1 : MvPolynomial σ R).coeff m = if 0 = m then 1 else 0 := by
  rw [MvPolynomial.coeff_one]; simp only [eq_comm]
lemma coeff_X_old {σ R : Type*} [DecidableEq σ] [CommSemiring R] (i : σ) (m : σ →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff m = if Finsupp.single i 1 = m then 1 else 0 := by
  rw [MvPolynomial.coeff_X]; simp only [eq_comm]

/-! ## Zariski closed sets -/

def ZClosed (Z : Set Pt) : Prop := ∃ I : Set (MvPolynomial Idx ℂ), Z = {φ | ∀ f ∈ I, MvPolynomial.eval φ f = 0}
def Irred (Z : Set Pt) : Prop :=
  Z.Nonempty ∧ ∀ C₁ C₂, ZClosed C₁ → ZClosed C₂ → Z ⊆ C₁ ∪ C₂ → Z ⊆ C₁ ∨ Z ⊆ C₂
/-- the coordinate space with coordinates `A` -/
def space (A : Finset Idx) : Set Pt := {φ | ∀ c, c ∉ A → φ c = 0}
/-- irreducible closed subvarieties of `space A` -/
def IsVar (A : Finset Idx) (M : Set Pt) : Prop := ZClosed M ∧ Irred M ∧ M ⊆ space A
/-- irreducible components -/
def IsComp (N Z : Set Pt) : Prop :=
  ZClosed N ∧ Irred N ∧ N ⊆ Z ∧ ∀ N', ZClosed N' → Irred N' → N ⊆ N' → N' ⊆ Z → N' = N

/-- the Zariski closure -/
def clos (S : Set Pt) : Set Pt := {φ | ∀ f : MvPolynomial Idx ℂ, (∀ ψ ∈ S, MvPolynomial.eval ψ f = 0) → MvPolynomial.eval φ f = 0}

lemma clos_closed (S : Set Pt) : ZClosed (clos S) :=
  ⟨{f | ∀ ψ ∈ S, MvPolynomial.eval ψ f = 0}, by ext φ; simp [clos]⟩
lemma subset_clos (S : Set Pt) : S ⊆ clos S := fun φ h f hf => hf φ h
lemma clos_subset {S C : Set Pt} (hC : ZClosed C) (h : S ⊆ C) : clos S ⊆ C := by
  obtain ⟨I, rfl⟩ := hC
  intro φ hφ f hf
  exact hφ f (fun ψ hψ => h hψ f hf)
lemma inter_closed {C D : Set Pt} (hC : ZClosed C) (hD : ZClosed D) : ZClosed (C ∩ D) := by
  obtain ⟨I, rfl⟩ := hC
  obtain ⟨J, rfl⟩ := hD
  refine ⟨I ∪ J, ?_⟩
  ext φ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  exact ⟨fun h f hf => hf.elim (h.1 f) (h.2 f), fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩⟩
lemma coord_closed (c : Idx) : ZClosed {φ : Pt | φ c = 0} :=
  ⟨{MvPolynomial.X c}, by ext φ; simp⟩
/-- preimages of closed sets under polynomial maps are closed -/
lemma preimage_closed (F : Idx → MvPolynomial Idx ℂ) {C : Set Pt} (hC : ZClosed C) :
    ZClosed {φ : Pt | (fun c => MvPolynomial.eval φ (F c)) ∈ C} := by
  obtain ⟨I, rfl⟩ := hC
  refine ⟨(fun f => MvPolynomial.bind₁ F f) '' I, ?_⟩
  ext φ
  simp only [Set.mem_setOf_eq, Set.forall_mem_image]
  have : ∀ f, MvPolynomial.eval φ (MvPolynomial.bind₁ F f) = MvPolynomial.eval (fun c => MvPolynomial.eval φ (F c)) f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, MvPolynomial.bind₁_X_right]
  simp only [this]

/-! ## The group of pairs of triangular matrices -/

/-- `(h, g)` acts by row operations downwards and column operations to the right, inside `space A` -/
def act (A : Finset Idx) (h g : ℕ → ℕ → ℂ) (φ : Pt) : Pt := fun c =>
  if c ∈ A then ∑ p ∈ Icc 1 c.1, ∑ k ∈ Icc 1 c.2.2, h c.1 p * g c.2.2 k * φ (p, c.2.1, k) else 0

/-- the diagonal entries which matter for `A` do not vanish -/
def Inv (A : Finset Idx) (h g : ℕ → ℕ → ℂ) : Prop := ∀ c ∈ A, h c.1 c.1 ≠ 0 ∧ g c.2.2 c.2.2 ≠ 0

def Stable (A : Finset Idx) (M : Set Pt) : Prop := ∀ h g, Inv A h g → ∀ φ ∈ M, act A h g φ ∈ M

def one' : ℕ → ℕ → ℂ := fun a b => if a = b then 1 else 0

lemma act_one {A : Finset Idx} (hA : ∀ c ∈ A, 1 ≤ c.1 ∧ 1 ≤ c.2.2) {φ : Pt} (hφ : φ ∈ space A) : act A one' one' φ = φ := by
  funext c
  unfold act
  split_ifs with hc
  · obtain ⟨h1, h2⟩ := hA c hc
    rw [sum_eq_single c.1, sum_eq_single c.2.2]
    · simp [one']
    · intro b _ hb; simp [one', Ne.symm hb]
    · intro hb; exact absurd (mem_Icc.2 ⟨h2, le_rfl⟩) hb
    · intro b _ hb; apply sum_eq_zero; intro k _; simp [one', Ne.symm hb]
    · intro hb; exact absurd (mem_Icc.2 ⟨h1, le_rfl⟩) hb
  · exact (hφ c hc).symm

/-- the segment from the identity to `h` -/
def seg (h : ℕ → ℕ → ℂ) (t : ℂ) : ℕ → ℕ → ℂ := fun a b => one' a b + t * (h a b - one' a b)

lemma seg_zero (h) : seg h 0 = one' := by funext a b; simp [seg]
lemma seg_one (h) : seg h 1 = h := by funext a b; simp [seg]

lemma act_closed (A : Finset Idx) (h g : ℕ → ℕ → ℂ) {C : Set Pt} (hC : ZClosed C) : ZClosed {φ : Pt | act A h g φ ∈ C} := by
  have := preimage_closed (fun c => if c ∈ A then ∑ p ∈ Icc 1 c.1, ∑ k ∈ Icc 1 c.2.2,
    MvPolynomial.C (h c.1 p * g c.2.2 k) * MvPolynomial.X (p, c.2.1, k) else 0) hC
  convert this using 4 with φ
  funext c
  unfold act
  by_cases hc : c ∈ A <;> simp [hc]

/-- along a segment, polynomial functions of the moved point are polynomials in the parameter -/
lemma act_poly (A : Finset Idx) (h g : ℕ → ℕ → ℂ) (φ : Pt) (f : MvPolynomial Idx ℂ) :
    ∃ P : Polynomial ℂ, ∀ t, P.eval t = MvPolynomial.eval (act A (seg h t) (seg g t) φ) f := by
  let F : Idx → Polynomial ℂ := fun c => if c ∈ A then ∑ p ∈ Icc 1 c.1, ∑ k ∈ Icc 1 c.2.2,
    (Polynomial.C (one' c.1 p) + Polynomial.X * Polynomial.C (h c.1 p - one' c.1 p)) *
    (Polynomial.C (one' c.2.2 k) + Polynomial.X * Polynomial.C (g c.2.2 k - one' c.2.2 k)) * Polynomial.C (φ (p, c.2.1, k)) else 0
  have hF : ∀ t c, (F c).eval t = act A (seg h t) (seg g t) φ c := by
    intro t c
    simp only [F, act, seg]
    split_ifs
    · simp [Polynomial.eval_finsetSum]
    · simp
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    exact ⟨P * F i, fun t => by simp [hP, hF]⟩

lemma seg_inv (A : Finset Idx) (h g : ℕ → ℕ → ℂ) : {t : ℂ | ¬ Inv A (seg h t) (seg g t)}.Finite := by
  apply Set.Finite.subset ((A.image fun c => (1 - h c.1 c.1)⁻¹) ∪ (A.image fun c => (1 - g c.2.2 c.2.2)⁻¹)).finite_toSet
  intro t ht
  simp only [Inv, Set.mem_setOf_eq, not_forall] at ht
  obtain ⟨c, hc, h1⟩ := ht
  have key : ∀ a : ℂ, 1 + t * (a - 1) = 0 → (1 - a)⁻¹ = t := by
    intro a ha
    have : t * (1 - a) = 1 := by linear_combination -ha
    exact (eq_inv_of_mul_eq_one_left this).symm
  simp only [coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe]
  by_cases h2 : seg h t c.1 c.1 = 0
  · left; exact ⟨c, hc, key _ (by simpa [seg, one'] using h2)⟩
  · right; refine ⟨c, hc, key _ ?_⟩
    have : seg g t c.2.2 c.2.2 = 0 := by by_contra h3; exact h1 ⟨h2, h3⟩
    simpa [seg, one'] using this

/-- **The group is connected**: it maps every irreducible component of a stable closed set to itself. -/
theorem comp_stable {A : Finset Idx} (hA : ∀ c ∈ A, 1 ≤ c.1 ∧ 1 ≤ c.2.2) {Z N : Set Pt} (hZ : ZClosed Z) (hZA : Z ⊆ space A)
    (hs : Stable A Z) (hN : IsComp N Z) : Stable A N := by
  obtain ⟨hNc, hNi, hNZ, hmax⟩ := hN
  intro h g hhg φ hφ
  let T : Set ℂ := {t | Inv A (seg h t) (seg g t)}
  have hTfin : Tᶜ.Finite := seg_inv A h g
  have hTinf : T.Infinite := by
    intro hf
    have : (Set.univ : Set ℂ).Finite := by rw [← Set.union_compl_self T]; exact hf.union hTfin
    exact Set.infinite_univ this
  have h0 : (0:ℂ) ∈ T := by
    intro c hc; rw [seg_zero, seg_zero]; simp [one']
  have h1 : (1:ℂ) ∈ T := by
    show Inv A (seg h 1) (seg g 1); rw [seg_one, seg_one]; exact hhg
  let S : Set Pt := {ψ | ∃ t ∈ T, ∃ χ ∈ N, ψ = act A (seg h t) (seg g t) χ}
  have hNS : N ⊆ S := fun χ hχ => ⟨0, h0, χ, hχ, by rw [seg_zero, seg_zero, act_one hA (hZA (hNZ hχ))]⟩
  have hSZ : S ⊆ Z := by rintro _ ⟨t, ht, χ, hχ, rfl⟩; exact hs _ _ ht χ (hNZ hχ)
  have hSi : Irred (clos S) := by
    refine ⟨hNi.1.mono (hNS.trans (subset_clos S)), fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    have hone : ∀ t ∈ T, (∀ χ ∈ N, act A (seg h t) (seg g t) χ ∈ C₁) ∨ (∀ χ ∈ N, act A (seg h t) (seg g t) χ ∈ C₂) := by
      intro t ht
      exact hNi.2 _ _ (act_closed A (seg h t) (seg g t) hC₁) (act_closed A (seg h t) (seg g t) hC₂)
        (fun χ hχ => hsub (subset_clos S ⟨t, ht, χ, hχ, rfl⟩))
    have full : ∀ C, ZClosed C → {t ∈ T | ∀ χ ∈ N, act A (seg h t) (seg g t) χ ∈ C}.Infinite → clos S ⊆ C := by
      intro C hC hinf
      apply clos_subset hC
      rintro _ ⟨t, _, χ, hχ, rfl⟩
      obtain ⟨I, rfl⟩ := hC
      intro f hf
      obtain ⟨P, hP⟩ := act_poly A h g χ f
      have hz : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply hinf.mono
        rintro s ⟨_, hs2⟩
        show P.eval s = 0
        rw [hP]; exact hs2 χ hχ f hf
      rw [← hP, hz]; simp
    have hun : T = {t ∈ T | ∀ χ ∈ N, act A (seg h t) (seg g t) χ ∈ C₁} ∪ {t ∈ T | ∀ χ ∈ N, act A (seg h t) (seg g t) χ ∈ C₂} := by
      ext t; constructor
      · intro ht; exact (hone t ht).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩)
      · rintro (h | h) <;> exact h.1
    rw [hun, Set.infinite_union] at hTinf
    exact hTinf.imp (full C₁ hC₁) (full C₂ hC₂)
  have := hmax (clos S) (clos_closed S) hSi (hNS.trans (subset_clos S)) (clos_subset hZ hSZ)
  rw [← this]
  exact subset_clos S ⟨1, h1, φ, hφ, by rw [seg_one, seg_one]⟩

/-! ## Double Schubert polynomials and positive expressions -/

def rate (a : ℕ × ℕ) : Poly := MvPolynomial.X (Sum.inl a.1) + MvPolynomial.X (Sum.inr a.2)

/-- the cells `(i, j)`, `i + j ≤ N`, row by row from the top, each row from right to left -/
def cells (N : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (N - 1)).flatMap fun i => ((List.range' 1 (N - i)).reverse).map fun j => (i, j)

def invs (N : ℕ) (τ : Equiv.Perm ℕ) : ℕ := #{a ∈ Icc 1 N ×ˢ Icc 1 N | a.1 < a.2 ∧ τ a.2 < τ a.1}

open scoped Classical in
/-- The double Schubert polynomial `𝔖_τ(x; -u)` for a permutation `τ` of `1, …, N`, as the sum over reduced pipe dreams
(Fomin–Kirillov, Bergeron–Billey, Knutson–Miller). -/
def dS (N : ℕ) (τ : Equiv.Perm ℕ) : Poly :=
  (((cells N).sublists.filter fun D =>
    (D.map fun a => Equiv.swap (a.1 + a.2 - 1) (a.1 + a.2)).prod = τ ∧ D.length = invs N τ).map fun D => (D.map rate).prod).sum

/-- `F` is a sum, with positive integer coefficients, of products of jump rates `x_p + u_k` (`p, k ≥ 1`, `p + k ≤ n`) and
double Schubert polynomials `𝔖_τ(x; -u)` -/
def PosForm (n : ℕ) (F : Poly) : Prop :=
  ∃ s : List (ℕ × List (ℕ × ℕ) × Equiv.Perm ℕ),
    (∀ t ∈ s, 0 < t.1 ∧ (∀ a ∈ t.2.1, 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 + a.2 ≤ n) ∧ ∀ a, a = 0 ∨ 2 * (n - 1) < a → t.2.2 a = a) ∧
    F = (s.map fun t => (t.1 : Poly) * (t.2.1.map rate).prod * dS (2 * (n - 1)) t.2.2).sum

lemma PosForm.zero (n : ℕ) : PosForm n 0 := ⟨[], by simp, by simp⟩
lemma PosForm.add {n : ℕ} {F G : Poly} (hF : PosForm n F) (hG : PosForm n G) : PosForm n (F + G) := by
  obtain ⟨s, hs, rfl⟩ := hF
  obtain ⟨t, ht, rfl⟩ := hG
  refine ⟨s ++ t, fun a ha => (List.mem_append.1 ha).elim (hs a) (ht a), by simp⟩
lemma PosForm.nsmul {n : ℕ} {F : Poly} (hF : PosForm n F) (m : ℕ) : PosForm n (m • F) := by
  induction m with
  | zero => simpa using PosForm.zero n
  | succ m ih => rw [succ_nsmul]; exact ih.add hF
lemma PosForm.sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Poly) (h : ∀ i ∈ s, PosForm n (F i)) : PosForm n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosForm.zero n
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma PosForm.rate_mul {n : ℕ} {F : Poly} (hF : PosForm n F) (a : ℕ × ℕ) (ha : 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 + a.2 ≤ n) :
    PosForm n (rate a * F) := by
  obtain ⟨s, hs, rfl⟩ := hF
  refine ⟨s.map fun t => (t.1, a :: t.2.1, t.2.2), ?_, ?_⟩
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    obtain ⟨h1, h2, h3⟩ := hs t' ht'
    refine ⟨h1, fun b hb => ?_, h3⟩
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ha
    · exact h2 b h
  · rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp, List.map_cons, List.prod_cons]
    ring

/-! ## The facts from the literature -/

/-- the sets of coordinates which occur in the argument -/
structure Good (A : Finset Idx) : Prop where
  pos : ∀ c ∈ A, 1 ≤ c.1 ∧ 1 ≤ c.2.2
  conv : ∀ i p₁ k₁ p₂ k₂ p₃ k₃, p₁ ≤ p₂ → p₂ ≤ p₃ → k₁ ≤ k₂ → k₂ ≤ k₃ → (p₁, i, k₁) ∈ A → (p₃, i, k₃) ∈ A → (p₂, i, k₂) ∈ A
  low : ∀ p k p' k', (p, 0, k) ∈ A → 1 ≤ p' → p' ≤ p → 1 ≤ k' → k' ≤ k → (p', 0, k') ∈ A

/-- the coordinates of `N × N` matrices -/
def box (N : ℕ) : Finset Idx := Icc 1 N ×ˢ ({0} ×ˢ Icc 1 N)

/-- restriction of a point to the coordinates in `A` -/
def restr (A : Finset Idx) (φ : Pt) : Pt := fun c => if c ∈ A then φ c else 0

lemma space_closed (A : Finset Idx) : ZClosed (space A) :=
  ⟨{f | ∃ c, c ∉ A ∧ f = MvPolynomial.X c}, by
    ext φ; constructor
    · rintro h _ ⟨c, hc, rfl⟩; simpa using h c hc
    · intro h c hc; simpa using h _ ⟨c, hc, rfl⟩⟩

/-- polynomial functions restricted to a line `φ + (1-t) y + t y'` -/
lemma line_poly (φ y y' : Pt) (f : MvPolynomial Idx ℂ) :
    ∃ P : Polynomial ℂ, ∀ t, P.eval t = MvPolynomial.eval (fun c => φ c + (y c + t * (y' c - y c))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    exact ⟨P * (Polynomial.C (φ i) + (Polynomial.C (y i) + Polynomial.X * Polynomial.C (y' i - y i))), fun t => by simp [hP]⟩

lemma shift_closed (y : Pt) {C : Set Pt} (hC : ZClosed C) : ZClosed {φ : Pt | (fun c => φ c + y c) ∈ C} := by
  have := preimage_closed (fun c => MvPolynomial.X c + MvPolynomial.C (y c)) hC
  simpa using this

/-- the product of a variety with an affine space is a variety -/
theorem cylinder_var {A A' : Finset Idx} (hA : A ⊆ A') {M : Set Pt} (hM : IsVar A M) : IsVar A' {φ ∈ space A' | restr A φ ∈ M} := by
  obtain ⟨hMc, hMi, hMA⟩ := hM
  set Z : Set Pt := {φ ∈ space A' | restr A φ ∈ M} with hZ
  let Y : Set Pt := {y | y ∈ space A' ∧ ∀ c ∈ A, y c = 0}
  have hadd : ∀ φ ∈ M, ∀ y ∈ Y, (fun c => φ c + y c) ∈ Z := by
    intro φ hφ y hy
    refine ⟨fun c hc => ?_, ?_⟩
    · show φ c + y c = 0
      rw [hMA hφ c (fun h => hc (hA h)), hy.1 c hc, add_zero]
    · have : restr A (fun c => φ c + y c) = φ := by
        funext c; unfold restr
        split_ifs with hc
        · show φ c + y c = φ c
          rw [hy.2 c hc, add_zero]
        · exact (hMA hφ c hc).symm
      rw [this]; exact hφ
  have hdec : ∀ ψ ∈ Z, ∃ φ ∈ M, ∃ y ∈ Y, ψ = fun c => φ c + y c := by
    rintro ψ ⟨h1, h2⟩
    refine ⟨restr A ψ, h2, fun c => if c ∈ A then 0 else ψ c, ⟨fun c hc => ?_, fun c hc => if_pos hc⟩, ?_⟩
    · show (if c ∈ A then 0 else ψ c) = 0
      rw [if_neg (fun h => hc (hA h))]; exact h1 c hc
    · funext c; unfold restr; by_cases hc : c ∈ A <;> simp [hc]
  refine ⟨?_, ⟨?_, ?_⟩, fun φ hφ => hφ.1⟩
  · have h1 := preimage_closed (fun c => if c ∈ A then MvPolynomial.X c else 0) hMc
    have h2 := inter_closed (space_closed A') h1
    convert h2 using 1
    ext φ
    simp only [hZ, Set.mem_setOf_eq, Set.mem_inter_iff]
    have : restr A φ = fun c => MvPolynomial.eval φ (if c ∈ A then MvPolynomial.X c else 0) := by
      funext c; unfold restr; by_cases hc : c ∈ A <;> simp [hc]
    rw [this]
  · obtain ⟨φ, hφ⟩ := hMi.1
    exact ⟨_, hadd φ hφ (fun _ => 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · intro C₁ C₂ hC₁ hC₂ hsub
    have hone : ∀ y ∈ Y, (∀ φ ∈ M, (fun c => φ c + y c) ∈ C₁) ∨ (∀ φ ∈ M, (fun c => φ c + y c) ∈ C₂) := fun y hy =>
      hMi.2 _ _ (shift_closed y hC₁) (shift_closed y hC₂) (fun φ hφ => hsub (hadd φ hφ y hy))
    by_contra hcon
    rw [not_or] at hcon
    have get : ∀ C, ¬ Z ⊆ C → ∃ y ∈ Y, ¬ ∀ φ ∈ M, (fun c => φ c + y c) ∈ C := by
      intro C hC
      by_contra h; push_neg at h
      refine hC (fun ψ hψ => ?_)
      obtain ⟨φ, hφ, y, hy, rfl⟩ := hdec ψ hψ
      exact h y hy φ hφ
    obtain ⟨y₁, hy₁, h₁⟩ := get C₁ hcon.1
    obtain ⟨y₂, hy₂, h₂⟩ := get C₂ hcon.2
    have hseg : ∀ t : ℂ, (fun c => y₁ c + t * (y₂ c - y₁ c)) ∈ Y := fun t =>
      ⟨fun c hc => by show y₁ c + t * (y₂ c - y₁ c) = 0; rw [hy₁.1 c hc, hy₂.1 c hc]; ring,
       fun c hc => by show y₁ c + t * (y₂ c - y₁ c) = 0; rw [hy₁.2 c hc, hy₂.2 c hc]; ring⟩
    have full : ∀ C, ZClosed C → {t : ℂ | ∀ φ ∈ M, (fun c => φ c + (y₁ c + t * (y₂ c - y₁ c))) ∈ C}.Infinite →
        ∀ t : ℂ, ∀ φ ∈ M, (fun c => φ c + (y₁ c + t * (y₂ c - y₁ c))) ∈ C := by
      rintro _ ⟨I, rfl⟩ hinf t φ hφ f hf
      obtain ⟨P, hP⟩ := line_poly φ y₁ y₂ f
      have hz : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply hinf.mono
        intro s hs
        show P.eval s = 0
        rw [hP]; exact hs φ hφ f hf
      rw [← hP, hz]; simp
    have hun : (Set.univ : Set ℂ) = {t : ℂ | ∀ φ ∈ M, (fun c => φ c + (y₁ c + t * (y₂ c - y₁ c))) ∈ C₁} ∪
        {t : ℂ | ∀ φ ∈ M, (fun c => φ c + (y₁ c + t * (y₂ c - y₁ c))) ∈ C₂} := by
      ext t; simp only [Set.mem_univ, true_iff]; exact hone _ (hseg t)
    have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    rw [hun, Set.infinite_union] at hinf
    rcases hinf with h | h
    · exact h₁ (fun φ hφ => by simpa using full C₁ hC₁ h 0 φ hφ)
    · exact h₂ (fun φ hφ => by simpa using full C₂ hC₂ h 1 φ hφ)

/-- **Standard facts about multidegrees**, used as hypotheses. `cls A M` is the class of the torus-stable subvariety `M` in the
equivariant Chow ring of the vector space with coordinates `A`, where the coordinate `(p, i, k)` has the weight `x_p + u_k`.
All facts are only stated for varieties which are stable under pairs of triangular matrices.
References: Miller–Sturmfels, Combinatorial commutative algebra, Ch. 8 and 15; Fulton, Duke 65 (1992); Knutson–Miller, Ann. 161 (2005). -/
structure MultidegreeTheory where
  cls : Finset Idx → Set Pt → Poly
  /-- a variety inside a coordinate hyperplane -/
  contained : ∀ A c M, Good A → c ∈ A → IsVar A M → Stable A M → (∀ φ ∈ M, φ c = 0) →
    cls A M = rate (c.1, c.2.2) * cls (A.erase c) M
  /-- the section with a coordinate hyperplane that does not contain the variety -/
  cut : ∀ A c M, Good A → c ∈ A → IsVar A M → Stable A M → (¬ ∀ φ ∈ M, φ c = 0) →
    ∃ (s : Finset (Set Pt)) (m : Set Pt → ℕ), (∀ N ∈ s, 0 < m N ∧ IsComp N (M ∩ {φ | φ c = 0})) ∧
      cls A M = ∑ N ∈ s, m N • cls (A.erase c) N
  /-- the product with an affine space has the same class -/
  cylinder : ∀ N A M, A ⊆ box N → Good A → IsVar A M → Stable A M →
    cls (box N) {φ ∈ space (box N) | restr A φ ∈ M} = cls A M
  /-- stable varieties of matrices are matrix Schubert varieties, and their classes are double Schubert polynomials -/
  schubert : ∀ N M, IsVar (box N) M → Stable (box N) M →
    ∃ τ : Equiv.Perm ℕ, (∀ a, a = 0 ∨ 2 * N < a → τ a = a) ∧ cls (box N) M = dS (2 * N) τ

/-! ## Cutting -/

lemma act_congr {A : Finset Idx} {h g h' g' : ℕ → ℕ → ℂ} (h1 : ∀ c ∈ A, ∀ b, h c.1 b = h' c.1 b) (h2 : ∀ c ∈ A, ∀ b, g c.2.2 b = g' c.2.2 b)
    (φ : Pt) : act A h g φ = act A h' g' φ := by
  funext c; unfold act
  split_ifs with hc
  · simp only [h1 c hc, h2 c hc]
  · rfl

/-- a matrix with the same rows as `h` where the diagonal entry is not zero, and unit rows elsewhere -/
def fix (h : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun a b => if h a a = 0 then one' a b else h a b
lemma fix_diag (h : ℕ → ℕ → ℂ) (a : ℕ) : fix h a a ≠ 0 := by unfold fix; split_ifs with h1 <;> simp [one', h1]
lemma act_fix {A : Finset Idx} {h g : ℕ → ℕ → ℂ} (hi : Inv A h g) (φ : Pt) : act A h g φ = act A (fix h) (fix g) φ :=
  act_congr (fun c hc b => by simp [fix, (hi c hc).1]) (fun c hc b => by simp [fix, (hi c hc).2]) φ

/-- `c` is minimal in its layer -/
def Minl (A : Finset Idx) (c : Idx) : Prop := c ∈ A ∧ ∀ p k, p ≤ c.1 → k ≤ c.2.2 → (p, c.2.1, k) ∈ A → p = c.1 ∧ k = c.2.2

lemma act_erase {A : Finset Idx} {c : Idx} (hc : Minl A c) (h g : ℕ → ℕ → ℂ) {φ : Pt} (hφ : φ ∈ space A) (h0 : φ c = 0) :
    act A h g φ = act (A.erase c) h g φ := by
  funext b; unfold act
  by_cases hb : b = c
  · subst hb
    rw [if_pos hc.1, if_neg (notMem_erase b A)]
    apply sum_eq_zero; intro p hp; apply sum_eq_zero; intro k hk
    rw [mem_Icc] at hp hk
    by_cases hm : (p, b.2.1, k) ∈ A
    · obtain ⟨h1, h2⟩ := hc.2 p k hp.2 hk.2 hm
      rw [h1, h2]; rw [show ((b.1, b.2.1, b.2.2) : Idx) = b from rfl, h0, mul_zero]
    · rw [hφ _ hm, mul_zero]
  · by_cases hA : b ∈ A
    · rw [if_pos hA, if_pos (mem_erase.2 ⟨hb, hA⟩)]
    · rw [if_neg hA, if_neg (fun h => hA (mem_of_mem_erase h))]

lemma section_stable {A : Finset Idx} {c : Idx} (hc : Minl A c) {M : Set Pt} (hMA : M ⊆ space A) (hs : Stable A M) :
    Stable (A.erase c) (M ∩ {φ | φ c = 0}) := by
  rintro h g hi φ ⟨hφ, h0⟩
  rw [act_fix hi, ← act_erase hc _ _ (hMA hφ) h0]
  refine ⟨hs _ _ (fun b _ => ⟨fix_diag h _, fix_diag g _⟩) φ hφ, ?_⟩
  show act A (fix h) (fix g) φ c = 0
  rw [act_erase hc _ _ (hMA hφ) h0]; unfold act; rw [if_neg (notMem_erase c A)]

lemma good_erase {A : Finset Idx} (hA : Good A) {c : Idx} (hc : Minl A c) (hi : 1 ≤ c.2.1) : Good (A.erase c) := by
  refine ⟨fun b hb => hA.pos b (mem_of_mem_erase hb), ?_, ?_⟩
  · intro i p₁ k₁ p₂ k₂ p₃ k₃ h1 h2 h3 h4 h5 h6
    rw [mem_erase] at h5 h6 ⊢
    refine ⟨?_, hA.conv i p₁ k₁ p₂ k₂ p₃ k₃ h1 h2 h3 h4 h5.2 h6.2⟩
    rintro rfl
    obtain ⟨e1, e2⟩ := hc.2 p₁ k₁ h1 h3 h5.2
    exact h5.1 (by rw [e1, e2])
  · intro p k p' k' h1 h2 h3 h4 h5
    rw [mem_erase] at h1 ⊢
    refine ⟨?_, hA.low p k p' k' h1.2 h2 h3 h4 h5⟩
    rintro rfl; simp at hi

/-- **The cutting argument.** -/
theorem pos_of_stable (μ : MultidegreeTheory) (n : ℕ) : ∀ (s : ℕ) (A : Finset Idx), #{c ∈ A | 1 ≤ c.2.1} = s → Good A →
    (∀ c ∈ A, c.1 ≤ n - 1 ∧ c.2.2 ≤ n - 1) → (∀ c ∈ A, 1 ≤ c.2.1 → c.1 + c.2.2 ≤ n) →
    ∀ M, IsVar A M → Stable A M → PosForm n (μ.cls A M) := by
  intro s
  induction s with
  | zero =>
    intro A hs hA hbox _ M hM hst
    have hi0 : ∀ c ∈ A, c.2.1 = 0 := by
      intro c hc
      by_contra h
      have : c ∈ ({c ∈ A | 1 ≤ c.2.1} : Finset Idx) := mem_filter.2 ⟨hc, by omega⟩
      rw [card_eq_zero] at hs; rw [hs] at this; exact absurd this (notMem_empty c)
    have hsub : A ⊆ box (n - 1) := by
      intro c hc
      have h1 := hA.pos c hc
      have h2 := hbox c hc
      simp only [box, mem_product, mem_Icc, mem_singleton]
      exact ⟨⟨h1.1, h2.1⟩, hi0 c hc, h1.2, h2.2⟩
    have hV := cylinder_var hsub hM
    have hcl := μ.cylinder (n - 1) A M hsub hA hM hst
    have hst' : Stable (box (n - 1)) {φ ∈ space (box (n - 1)) | restr A φ ∈ M} := by
      rintro h g hi φ ⟨_, h2⟩
      refine ⟨fun c hc => by unfold act; rw [if_neg hc], ?_⟩
      have : restr A (act (box (n - 1)) h g φ) = act A h g (restr A φ) := by
        funext c
        unfold restr act
        by_cases hc : c ∈ A
        · rw [if_pos hc, if_pos (hsub hc), if_pos hc]
          apply sum_congr rfl; intro p hp; apply sum_congr rfl; intro k hk
          rw [mem_Icc] at hp hk
          have hm : (p, c.2.1, k) ∈ A := by
            rw [hi0 c hc]
            refine hA.low c.1 c.2.2 p k ?_ hp.1 hp.2 hk.1 hk.2
            rw [← hi0 c hc]; exact hc
          show _ = _ * (if (p, c.2.1, k) ∈ A then φ (p, c.2.1, k) else 0)
          rw [if_pos hm]
        · rw [if_neg hc, if_neg hc]
      show restr A (act (box (n - 1)) h g φ) ∈ M
      rw [this]
      exact hst h g (fun c hc => hi c (hsub hc)) _ h2
    obtain ⟨τ, h1, h2⟩ := μ.schubert (n - 1) _ hV hst'
    refine ⟨[(1, [], τ)], ?_, ?_⟩
    · intro t ht; rw [List.mem_singleton] at ht; subst ht; exact ⟨one_pos, by simp, h1⟩
    · rw [← hcl, h2]; simp
  | succ s ih =>
    intro A hs hA hbox hw M hM hst
    have hne : ({c ∈ A | 1 ≤ c.2.1} : Finset Idx).Nonempty := by rw [← card_pos]; omega
    obtain ⟨c, hc, hmin⟩ := exists_min_image _ (fun c : Idx => c.1 + c.2.2) hne
    rw [mem_filter] at hc
    have hcm : Minl A c := by
      refine ⟨hc.1, fun p k hp hk hm => ?_⟩
      have := hmin (p, c.2.1, k) (mem_filter.2 ⟨hm, hc.2⟩)
      simp only at this; omega
    have hG := good_erase hA hcm hc.2
    have hcard : #{b ∈ A.erase c | 1 ≤ b.2.1} = s := by
      have : ({b ∈ A.erase c | 1 ≤ b.2.1} : Finset Idx) = ({b ∈ A | 1 ≤ b.2.1} : Finset Idx).erase c := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_filter.2 hc), hs]; rfl
    have ih' := ih (A.erase c) hcard hG (fun b hb => hbox b (mem_of_mem_erase hb)) (fun b hb => hw b (mem_of_mem_erase hb))
    have hsp : ∀ N : Set Pt, N ⊆ M ∩ {φ | φ c = 0} → N ⊆ space (A.erase c) := by
      intro N hN φ hφ b hb
      by_cases hbc : b = c
      · rw [hbc]; exact (hN hφ).2
      · exact hM.2.2 (hN hφ).1 b (fun h => hb (mem_erase.2 ⟨hbc, h⟩))
    have hsec := section_stable hcm hM.2.2 hst
    by_cases hin : ∀ φ ∈ M, φ c = 0
    · have hMeq : M ∩ {φ | φ c = 0} = M := Set.inter_eq_left.2 hin
      rw [hMeq] at hsec
      rw [μ.contained A c M hA hc.1 hM hst hin]
      exact (ih' M ⟨hM.1, hM.2.1, hsp M (by rw [hMeq])⟩ hsec).rate_mul _ ⟨(hA.pos c hc.1).1, (hA.pos c hc.1).2, hw c hc.1 hc.2⟩
    · obtain ⟨S, m, hS, hcl⟩ := μ.cut A c M hA hc.1 hM hst hin
      rw [hcl]
      apply PosForm.sum; intro N hN
      obtain ⟨_, hNc⟩ := hS N hN
      exact (ih' N ⟨hNc.1, hNc.2.1, hsp N hNc.2.2.1⟩
        (comp_stable hG.pos (inter_closed hM.1 (coord_closed c)) (hsp _ (le_refl _)) hsec hNc)).nsmul _

/-! ## The variety of a state -/

/-- The data of a state: `w` is obtained from `12…n` by moves of types `r 1 ≥ r 2 ≥ … ≥ r m`, `1 ≤ r j ≤ n - 2`, where type `t`
occurs at most `n - 1 - t` times. -/
structure Moves (n m : ℕ) (r : ℕ → ℕ) : Prop where
  range : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ r j ∧ r j + 2 ≤ n
  anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → r j ≤ r i
  mult : ∀ t, 1 ≤ t → #{j ∈ Icc 1 m | r j = t} ≤ n - 1 - t

variable (n m : ℕ) (r : ℕ → ℕ)

def b (j : ℕ) : ℕ := n - 1 - r j
def lam (j : ℕ) : ℕ := #{i ∈ Icc 1 m | i + b n r i < j}
def d (j : ℕ) : ℕ := j - 1 - lam n m r j
def q (j : ℕ) : ℕ := n - 1 - d n m r j
/-- `q j ≥ p ↔ j ≤ J p` for `1 ≤ j ≤ m` -/
def J (p : ℕ) : ℕ := #{j ∈ Icc 1 m | p ≤ q n m r j}

/-- `InK j i k`: the vector `z^i e_k` belongs to the coordinate space `K^(j) = E_(b_j+1) ⊕ z K^(λ_j)` -/
inductive InK : ℕ → ℕ → ℕ → Prop
  | base (j k : ℕ) : 1 ≤ j → 1 ≤ k → k ≤ b n r j + 1 → InK j 0 k
  | step (j i k : ℕ) : 1 ≤ j → InK (lam n m r j) i k → InK j (i + 1) k

open scoped Classical in
/-- the coordinates of `S_w`: the form `φ_p` is defined on `K^(J_p)` -/
def Aw : Finset Idx := {c ∈ Icc 1 (n - 1) ×ˢ (range (m + 1) ×ˢ Icc 1 (n - 1)) | InK n m r (J n m r c.1) c.2.1 c.2.2}

abbrev Vec := ℕ × ℕ →₀ ℂ
/-- `E_s = ⟨e_1, …, e_s⟩` -/
def E (s : ℕ) : Submodule ℂ Vec := Finsupp.supported ℂ ℂ {a | a.1 = 0 ∧ 1 ≤ a.2 ∧ a.2 ≤ s}
/-- multiplication by `z` -/
def Tz : Vec →ₗ[ℂ] Vec := Finsupp.lmapDomain ℂ ℂ fun a : ℕ × ℕ => (a.1 + 1, a.2)

/-- the points of the tower `Y` of projective bundles: flags with `W_j ⊆ E_(b_j+1) ⊕ z W_(λ_j)` -/
structure IsFlag (W : ℕ → Submodule ℂ Vec) : Prop where
  zero : W 0 = ⊥
  mono : ∀ j, j < m → W j ≤ W (j + 1)
  dim : ∀ j, j ≤ m → Module.finrank ℂ (W j) = j
  inc : ∀ j, 1 ≤ j → j ≤ m → W j ≤ E (b n r j + 1) ⊔ (W (lam n m r j)).map Tz

/-- the value of the linear form `φ_p` -/
def pair (φ : Pt) (p : ℕ) : Vec →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun a : ℕ × ℕ => φ (p, a.1, a.2)

/-- **The variety `M_w`**: tuples of linear forms such that for some flag in `Y`, every `φ_p` vanishes on `W_(J_p)`. -/
def Mw : Set Pt := {φ ∈ space (Aw n m r) | ∃ W, IsFlag n m r W ∧ ∀ p, 1 ≤ p → p ≤ n - 1 → ∀ v ∈ W (J n m r p), pair φ p v = 0}

variable {n m r}

lemma b_mono (D : Moves n m r) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ m) : b n r i ≤ b n r j := by
  have := D.anti i j h1 h2 h3; unfold b; omega

lemma lam_lt {j : ℕ} (hj : 1 ≤ j) : lam n m r j < j := by
  have : lam n m r j ≤ #(Icc 1 (j - 1)) := by
    apply card_le_card; intro i hi; simp only [mem_filter, mem_Icc] at hi ⊢; omega
  rw [Nat.card_Icc] at this; omega

lemma lam_mono {i j : ℕ} (h : i ≤ j) : lam n m r i ≤ lam n m r j := by
  apply card_le_card; intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

/-- a downward closed subset of `1..m` with `l ≥ 1` elements contains `l` -/
lemma card_mem (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → P j → P i) (h : 1 ≤ #{j ∈ Icc 1 m | P j}) :
    #{j ∈ Icc 1 m | P j} ≤ m ∧ P #{j ∈ Icc 1 m | P j} := by
  set l := #{j ∈ Icc 1 m | P j} with hl
  have hlm : l ≤ m := by
    have h1 : #{j ∈ Icc 1 m | P j} ≤ #(Icc 1 m) := card_filter_le _ _
    rw [← hl, Nat.card_Icc] at h1; omega
  refine ⟨hlm, ?_⟩
  by_contra hc
  have : l ≤ #(Icc 1 (l - 1)) := by
    rw [hl]; apply card_le_card; intro j hj
    rw [← hl]
    simp only [mem_filter, mem_Icc] at hj ⊢
    refine ⟨hj.1.1, ?_⟩
    by_contra h2
    exact hc (hP l j h (by omega) hj.1.2 hj.2)
  rw [Nat.card_Icc] at this; omega

lemma lam_mem (D : Moves n m r) {j : ℕ} (h : 1 ≤ lam n m r j) : lam n m r j ≤ m ∧ lam n m r j + b n r (lam n m r j) < j :=
  card_mem (fun i => i + b n r i < j) (fun i i' h1 h2 h3 h4 => by have := b_mono D h1 h2 h3; omega) h

lemma d_mono (D : Moves n m r) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) : d n m r i ≤ d n m r j := by
  have key : lam n m r j ≤ lam n m r i + (j - i) := by
    have h3 : ({x ∈ Icc 1 m | x + b n r x < j} : Finset ℕ) ⊆ {x ∈ Icc 1 m | x + b n r x < i} ∪ {x ∈ Icc 1 m | i ≤ x + b n r x ∧ x + b n r x < j} := by
      intro x hx; simp only [mem_filter, mem_union] at hx ⊢; by_cases h : x + b n r x < i
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨hx.1, by omega, hx.2⟩
    have h4 : #{x ∈ Icc 1 m | i ≤ x + b n r x ∧ x + b n r x < j} ≤ #(Ico i j) := by
      apply card_le_card_of_injOn (fun x => x + b n r x)
      · intro x hx; simp only [coe_filter, Set.mem_setOf_eq] at hx; simp only [coe_Ico, Set.mem_Ico]; exact hx.2
      · intro x hx y hy hxy
        simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hx hy
        simp only at hxy
        rcases Nat.lt_trichotomy x y with h | h | h
        · have := b_mono D hx.1.1 h.le hy.1.2; omega
        · exact h
        · have := b_mono D hy.1.1 h.le hx.1.2; omega
    rw [Nat.card_Ico] at h4
    calc lam n m r j ≤ _ := card_le_card h3
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left h4 _
  have := lam_lt (n := n) (m := m) (r := r) h1
  have := lam_lt (n := n) (m := m) (r := r) (h1.trans h2)
  unfold d; omega

lemma J_le (p : ℕ) : J n m r p ≤ m := by
  have := card_filter_le (Icc 1 m) (fun j => p ≤ q n m r j); rw [Nat.card_Icc] at this; unfold J; omega
lemma J_anti {p p' : ℕ} (h : p' ≤ p) : J n m r p ≤ J n m r p' := by
  apply card_le_card; intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
lemma J_mem (D : Moves n m r) {p : ℕ} (h : 1 ≤ J n m r p) : p ≤ q n m r (J n m r p) :=
  (card_mem (fun j => p ≤ q n m r j) (fun i j h1 h2 h3 h4 => by have := d_mono D h1 h2; unfold q at *; omega) h).2

lemma InK.bounds (D : Moves n m r) {j i k : ℕ} (h : InK n m r j i k) : j ≤ m → 1 ≤ j ∧ 1 ≤ k ∧ k ≤ b n r j + 1 ∧ i < j := by
  induction h with
  | base j k h1 h2 h3 => intro _; exact ⟨h1, h2, h3, h1⟩
  | step j i k h1 _ ih =>
    intro hj
    have h2 := lam_lt (n := n) (m := m) (r := r) h1
    obtain ⟨h3, h4, h5, h6⟩ := ih (by omega)
    have := b_mono D h3 h2.le hj
    exact ⟨h1, h4, by omega, by omega⟩

/-- **only jump rates occur**: a coordinate `z^(i+1) e_k` of `K^(j)` has `k ≤ d_j + 1` -/
lemma InK.step_bound (D : Moves n m r) {j i k : ℕ} (hj : j ≤ m) (h : InK n m r j (i + 1) k) : k ≤ d n m r j + 1 := by
  cases h with
  | step _ _ _ h1 h2 =>
    have h3 := lam_lt (n := n) (m := m) (r := r) h1
    obtain ⟨h4, _, h5, _⟩ := h2.bounds D (by omega)
    have h6 := (lam_mem D h4).2
    unfold d; omega

lemma InK.mono (D : Moves n m r) {j i k : ℕ} (h : InK n m r j i k) : ∀ j', j ≤ j' → j' ≤ m → InK n m r j' i k := by
  induction h with
  | base j k h1 h2 h3 =>
    intro j' h4 h5; have := b_mono D h1 h4 h5; exact .base j' k (by omega) h2 (by omega)
  | step j i k h1 _ ih =>
    intro j' h4 h5
    have := lam_lt (n := n) (m := m) (r := r) (h1.trans h4)
    exact .step j' i k (by omega) (ih _ (lam_mono h4) (by omega))

lemma InK.low {j i k : ℕ} (h : InK n m r j i k) : ∀ k', 1 ≤ k' → k' ≤ k → InK n m r j i k' := by
  induction h with
  | base j k h1 h2 h3 => intro k' h4 h5; exact .base j k' h1 h4 (by omega)
  | step j i k h1 _ ih => intro k' h4 h5; exact .step j i k' h1 (ih k' h4 h5)

lemma mem_Aw (D : Moves n m r) {p i k : ℕ} : (p, i, k) ∈ Aw n m r ↔ 1 ≤ p ∧ p ≤ n - 1 ∧ InK n m r (J n m r p) i k := by
  unfold Aw
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1.1, h1.2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, h6, h7⟩ := h3.bounds D (J_le p)
    have h8 := J_le (n := n) (m := m) (r := r) p
    have h9 := D.range _ h4 h8
    refine ⟨⟨⟨h1, h2⟩, by omega, h5, ?_⟩, h3⟩
    unfold b at h6; omega

lemma Aw_good (D : Moves n m r) : Good (Aw n m r) := by
  have low : ∀ i p k p' k', (p, i, k) ∈ Aw n m r → 1 ≤ p' → p' ≤ p → 1 ≤ k' → k' ≤ k → (p', i, k') ∈ Aw n m r := by
    intro i p k p' k' h h1 h2 h3 h4
    rw [mem_Aw D] at h ⊢
    exact ⟨h1, by omega, (h.2.2.low k' h3 h4).mono D _ (J_anti h2) (J_le _)⟩
  have pos : ∀ c ∈ Aw n m r, 1 ≤ c.1 ∧ 1 ≤ c.2.2 := by
    rintro ⟨p, i, k⟩ hc
    rw [mem_Aw D] at hc
    exact ⟨hc.1, (hc.2.2.bounds D (J_le p)).2.1⟩
  refine ⟨pos, ?_, fun p k p' k' => low 0 p k p' k'⟩
  intro i p₁ k₁ p₂ k₂ p₃ k₃ h1 h2 h3 h4 h5 h6
  have := pos _ h5
  simp only at this
  exact low i p₃ k₃ p₂ k₂ h6 (by omega) h2 (by omega) h4

lemma Aw_box (D : Moves n m r) : ∀ c ∈ Aw n m r, c.1 ≤ n - 1 ∧ c.2.2 ≤ n - 1 := by
  intro c hc; unfold Aw at hc
  simp only [mem_filter, mem_product, mem_Icc] at hc; exact ⟨hc.1.1.2, hc.1.2.2.2⟩

lemma Aw_rates (D : Moves n m r) : ∀ c ∈ Aw n m r, 1 ≤ c.2.1 → c.1 + c.2.2 ≤ n := by
  rintro ⟨p, i, k⟩ hc hi
  rw [mem_Aw D] at hc
  simp only at hi ⊢
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have h1 := hc.2.2.step_bound D (J_le p)
  have h2 := J_mem D (hc.2.2.bounds D (J_le p)).1
  unfold q at h2; omega

/-! ## The group acts on the flags -/

lemma flag_supp {W : ℕ → Submodule ℂ Vec} (hW : IsFlag n m r W) : ∀ j, j ≤ m →
    W j ≤ Finsupp.supported ℂ ℂ {a : ℕ × ℕ | InK n m r j a.1 a.2} := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [hW.zero]; exact bot_le
    · refine (hW.inc j h hj).trans (sup_le ?_ ?_)
      · apply Finsupp.supported_mono
        rintro ⟨i, k⟩ ⟨h1, h2, h3⟩
        simp only at h1 h2 h3
        subst h1; exact .base j k h h2 h3
      · have hl := lam_lt (n := n) (m := m) (r := r) h
        refine (Submodule.map_mono (ih _ hl (by omega))).trans ?_
        unfold Tz
        rw [Finsupp.lmapDomain_supported]
        apply Finsupp.supported_mono
        rintro _ ⟨⟨i, k⟩, h1, rfl⟩
        exact (InK.step j i k h h1 : InK n m r j (i + 1) k)

lemma flag_mono {W : ℕ → Submodule ℂ Vec} (hW : IsFlag n m r W) {i j : ℕ} (h : i ≤ j) (hj : j ≤ m) : W i ≤ W j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (hW.mono j (by omega))

/-- the matrix `g`, extended by `1` to the unused index 0 -/
def gg (g : ℕ → ℕ → ℂ) (k k' : ℕ) : ℂ := if k' = 0 then (if k = 0 then 1 else 0) else fix g k k'
lemma gg_diag (g) (k : ℕ) : gg g k k ≠ 0 := by
  unfold gg; split_ifs with h
  · simp
  · exact fix_diag g k

/-- `g` as a linear map on `V`: `z^i e_k ↦ ∑_{k' ≤ k} g_{k k'} z^i e_{k'}` -/
def Gm (g : ℕ → ℕ → ℂ) : Vec →ₗ[ℂ] Vec :=
  Finsupp.linearCombination ℂ fun a : ℕ × ℕ => ∑ k ∈ range (a.2 + 1), gg g a.2 k • (Finsupp.single (a.1, k) 1 : Vec)

lemma Gm_single (g) (i k : ℕ) : Gm g (Finsupp.single (i, k) 1) = ∑ k' ∈ range (k + 1), gg g k k' • (Finsupp.single (i, k') 1 : Vec) := by
  simp [Gm]

lemma Gm_surj (g) (i : ℕ) (S : Submodule ℂ Vec) : ∀ k, (∀ k', k' ≤ k → (1 ≤ k → 1 ≤ k') → (Finsupp.single (i, k') 1 : Vec) ∈ S) →
    (Finsupp.single (i, k) 1 : Vec) ∈ S.map (Gm g) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hS
    have h1 : Gm g (Finsupp.single (i, k) 1) ∈ S.map (Gm g) := Submodule.mem_map_of_mem (hS k le_rfl (fun h => h))
    rw [Gm_single, sum_range_succ] at h1
    have h2 : ∑ k' ∈ range k, gg g k k' • (Finsupp.single (i, k') 1 : Vec) ∈ S.map (Gm g) := by
      apply Submodule.sum_mem; intro k' hk'
      rw [mem_range] at hk'
      rcases Nat.eq_zero_or_pos k' with h | h
      · subst h
        have : gg g k 0 = 0 := by unfold gg; rw [if_pos rfl, if_neg (by omega)]
        rw [this, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (ih k' hk' (fun k'' h3 h4 => hS k'' (by omega) (fun _ => h4 h)))
    have h3 := (Submodule.add_mem_iff_right _ h2).1 h1
    exact (Submodule.smul_mem_iff _ (gg_diag g k)).1 h3

lemma Gm_inj (g) : Function.Injective (Gm g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  obtain ⟨a, ha, hmax⟩ := exists_max_image v.support (fun a => a.2) (Finsupp.support_nonempty_iff.2 hne)
  have h1 : (Gm g v) a = 0 := by rw [hv]; rfl
  unfold Gm at h1
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h1
  rw [sum_eq_single a] at h1
  · rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, sum_eq_single a.2] at h1
    · simp only [Finsupp.smul_apply, Prod.mk.eta, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
      exact (mul_ne_zero (Finsupp.mem_support_iff.1 ha) (gg_diag g a.2)) h1
    · intro k _ hk
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (by intro h; exact hk (congrArg Prod.snd h).symm |>.elim), smul_zero]
    · intro h; simp at h
  · intro a' ha' hne'
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
    rw [sum_eq_zero, smul_zero]
    intro k hk
    rw [mem_range] at hk
    have := hmax a' ha'
    rw [Finsupp.smul_apply]
    by_cases h : (a'.1, k) = a
    · exfalso
      have e1 : a'.1 = a.1 := by rw [← h]
      have e2 : k = a.2 := by rw [← h]
      exact hne' (Prod.ext e1 (by omega))
    · rw [single_apply_old, if_neg h, smul_zero]
  · intro h; exact absurd ha h

lemma Gm_bij (g) : Function.Bijective (Gm g) := by
  refine ⟨Gm_inj g, ?_⟩
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← Finsupp.supported_univ, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨⟨i, k⟩, _, rfl⟩
  rw [← Submodule.map_top]
  exact Gm_surj g i ⊤ k (fun _ _ _ => Submodule.mem_top)

lemma Gm_Tz (g) (v : Vec) : Gm g (Tz v) = Tz (Gm g v) := by
  have : (Gm g).comp Tz = Tz.comp (Gm g) := by
    apply Finsupp.lhom_ext'
    rintro ⟨i, k⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [Gm_single]
    unfold Tz
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Gm_single, map_sum]
    apply sum_congr rfl; intro k' _
    rw [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun this v

lemma E_le_map (g) (s : ℕ) : E s ≤ (E s).map (Gm g) := by
  nth_rw 1 [E]
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨⟨i, k⟩, ⟨h1, h2, h3⟩, rfl⟩
  simp only at h1 h2 h3
  subst h1
  apply Gm_surj
  intro k' h4 h5
  unfold E
  exact Finsupp.single_mem_supported _ _ ⟨rfl, h5 h2, h4.trans h3⟩

/-- the flag `g⁻¹ W` -/
lemma flag_map (g) {W : ℕ → Submodule ℂ Vec} (hW : IsFlag n m r W) : IsFlag n m r (fun j => (W j).comap (Gm g)) := by
  let e := LinearEquiv.ofBijective (Gm g) (Gm_bij g)
  have he : ∀ S : Submodule ℂ Vec, S.comap (Gm g) = S.map (e.symm : Vec →ₗ[ℂ] Vec) := by
    intro S; exact (Submodule.map_equiv_eq_comap_symm e.symm S).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (W 0).comap (Gm g) = ⊥
    rw [hW.zero]; exact LinearMap.ker_eq_bot.2 (Gm_inj g)
  · intro j hj; exact Submodule.comap_mono (hW.mono j hj)
  · intro j hj
    show Module.finrank ℂ ((W j).comap (Gm g)) = j
    rw [he, LinearEquiv.finrank_map_eq]; exact hW.dim j hj
  · intro j h1 h2 v hv
    have h3 := hW.inc j h1 h2 hv
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h3
    obtain ⟨x', hx', rfl⟩ := E_le_map g _ hx
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨w', rfl⟩ := (Gm_bij g).2 w
    rw [← Gm_Tz, ← map_add] at hxy
    rw [← Gm_inj g hxy]
    exact Submodule.add_mem_sup hx' (Submodule.mem_map_of_mem hw)

/-- **`M_w` is stable under the group.** -/
theorem Mw_stable (D : Moves n m r) : Stable (Aw n m r) (Mw n m r) := by
  rintro h g hi φ ⟨_, W, hW, hv⟩
  refine ⟨fun c hc => by unfold act; rw [if_neg hc], fun j => (W j).comap (Gm g), flag_map g hW, ?_⟩
  intro p hp1 hp2 v hvW
  rw [act_fix hi]
  have key : Set.EqOn (pair (act (Aw n m r) (fix h) (fix g) φ) p) (⇑(∑ p' ∈ Icc 1 p, fix h p p' • (pair φ p').comp (Gm g) : Vec →ₗ[ℂ] ℂ))
      (Finsupp.supported ℂ ℂ {a : ℕ × ℕ | InK n m r (J n m r p) a.1 a.2}) := by
    rw [Finsupp.supported_eq_span_single]
    apply LinearMap.eqOn_span
    rintro _ ⟨⟨i, k⟩, hK, rfl⟩
    have hK' : InK n m r (J n m r p) i k := hK
    have hmem : (p, i, k) ∈ Aw n m r := (mem_Aw D).2 ⟨hp1, hp2, hK'⟩
    have hk := (hK'.bounds D (J_le p)).2.1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Gm_single]
    unfold pair
    rw [Finsupp.linearCombination_single, one_smul]
    unfold act
    rw [if_pos hmem]
    apply sum_congr rfl; intro p' _
    rw [map_sum, smul_eq_mul, mul_sum]
    have : range (k + 1) = insert 0 (Icc 1 k) := by ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [this, sum_insert (by simp)]
    have h0 : gg g k 0 = 0 := by unfold gg; rw [if_pos rfl, if_neg (by omega)]
    rw [h0, zero_smul, map_zero, mul_zero, zero_add]
    apply sum_congr rfl; intro k' hk'
    rw [mem_Icc] at hk'
    rw [map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
    have : gg g k k' = fix g k k' := by unfold gg; rw [if_neg (by omega)]
    rw [this]; ring
  have hsup := flag_supp (flag_map g hW) _ (J_le p) hvW
  rw [key hsup]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  apply sum_eq_zero; intro p' hp'
  rw [mem_Icc] at hp'
  rw [hv p' hp'.1 (by omega) _ (flag_mono hW (J_anti hp'.2) (J_le p') hvW), smul_zero]

/-! ## `M_w` is irreducible: a polynomial parametrization -/

/-- images of nonempty principal open sets of an affine space under polynomial maps are irreducible -/
lemma irred_image {ι : Type*} (Φ : Idx → MvPolynomial ι ℂ) (g : MvPolynomial ι ℂ) (a₀ : ι → ℂ) (h₀ : MvPolynomial.eval a₀ g ≠ 0) :
    Irred {φ : Pt | ∃ a, MvPolynomial.eval a g ≠ 0 ∧ φ = fun c => MvPolynomial.eval a (Φ c)} := by
  refine ⟨⟨_, a₀, h₀, rfl⟩, ?_⟩
  rintro _ _ ⟨I, rfl⟩ ⟨I', rfl⟩ hsub
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨_, ⟨a₁, h₁, rfl⟩, hn₁⟩, ⟨_, ⟨a₂, h₂, rfl⟩, hn₂⟩⟩ := hcon
  simp only [Set.mem_setOf_eq, not_forall] at hn₁ hn₂
  obtain ⟨f₁, hf₁, hv₁⟩ := hn₁
  obtain ⟨f₂, hf₂, hv₂⟩ := hn₂
  have hb : ∀ (a : ι → ℂ) f, MvPolynomial.eval a (MvPolynomial.bind₁ Φ f) = MvPolynomial.eval (fun c => MvPolynomial.eval a (Φ c)) f := by
    intro a f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, MvPolynomial.bind₁_X_right]
  have n0 : ∀ (p : MvPolynomial ι ℂ) a, MvPolynomial.eval a p ≠ 0 → p ≠ 0 := by rintro p a h rfl; simp at h
  have hprod : MvPolynomial.bind₁ Φ f₁ * MvPolynomial.bind₁ Φ f₂ * g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (n0 _ a₁ (by rw [hb]; exact hv₁)) (n0 _ a₂ (by rw [hb]; exact hv₂))) (n0 _ a₀ h₀)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (MvPolynomial.bind₁ Φ f₁ * MvPolynomial.bind₁ Φ f₂ * g) ≠ 0 := by
    by_contra h; push_neg at h
    exact hprod (MvPolynomial.funext fun x => by rw [h x]; simp)
  rw [map_mul, map_mul, hb, hb] at ha
  have ha1 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have ha2 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  rcases hsub ⟨a, right_ne_zero_of_mul ha, rfl⟩ with h | h
  · exact ha1 (h f₁ hf₁)
  · exact ha2 (h f₂ hf₂)

section Param
variable {R S : Type*} [CommRing R] [CommRing S]

/-- the vectors `v_j = ∑_{k ≤ b_j + 1} α_{jk} e_k + ∑_{l ≤ λ_j} γ_{jl} z v_l`, by their coordinates -/
def vv (n m : ℕ) (r : ℕ → ℕ) (α γ : ℕ → ℕ → R) (j : ℕ) (c : ℕ × ℕ) : R :=
  (if c.1 = 0 ∧ 1 ≤ c.2 ∧ c.2 ≤ b n r j + 1 then α j c.2 else 0) +
    ∑ l : Fin j, if 1 ≤ l.1 ∧ l.1 ≤ lam n m r j then γ j l.1 * (if 1 ≤ c.1 then vv n m r α γ l.1 (c.1 - 1, c.2) else 0) else 0
termination_by j
decreasing_by exact l.2

lemma vv_map (f : R →+* S) (α γ : ℕ → ℕ → R) : ∀ j c,
    f (vv n m r α γ j c) = vv n m r (fun a b => f (α a b)) (fun a b => f (γ a b)) j c := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro c
    rw [vv, vv, map_add, map_sum]
    congr 1
    · split_ifs <;> simp
    · apply sum_congr rfl; intro l _
      split_ifs
      · rw [map_mul, ih l.1 l.2]
      · simp
      · simp

variable (bx : Finset (ℕ × ℕ))

/-- the functional `x ↦ ∑ ℓ_c x_c` -/
def fn (ℓ : ℕ × ℕ → R) : (ℕ × ℕ → R) →ₗ[R] R := ∑ c ∈ bx, ℓ c • LinearMap.proj c
lemma fn_apply (ℓ x : ℕ × ℕ → R) : fn bx ℓ x = ∑ c ∈ bx, ℓ c * x c := by simp [fn]

/-- a multiple of the projection along `v_1, …, v_s`, without denominators -/
def pr (v ℓ : ℕ → ℕ × ℕ → R) : ℕ → (ℕ × ℕ → R) →ₗ[R] (ℕ × ℕ → R)
  | 0 => LinearMap.id
  | s + 1 => (fn bx (ℓ (s + 1)) (pr v ℓ s (v (s + 1)))) • pr v ℓ s - ((fn bx (ℓ (s + 1))).comp (pr v ℓ s)).smulRight (pr v ℓ s (v (s + 1)))

def cc (v ℓ : ℕ → ℕ × ℕ → R) (s : ℕ) : R := fn bx (ℓ (s + 1)) (pr bx v ℓ s (v (s + 1)))

lemma pr_succ (v ℓ : ℕ → ℕ × ℕ → R) (s : ℕ) (x : ℕ × ℕ → R) : pr bx v ℓ (s + 1) x =
    cc bx v ℓ s • pr bx v ℓ s x - fn bx (ℓ (s + 1)) (pr bx v ℓ s x) • pr bx v ℓ s (v (s + 1)) := by
  simp [pr, cc]

lemma pr_map (f : R →+* S) (v ℓ : ℕ → ℕ × ℕ → R) : ∀ s x c,
    f (pr bx v ℓ s x c) = pr bx (fun a b => f (v a b)) (fun a b => f (ℓ a b)) s (fun e => f (x e)) c := by
  intro s
  induction s with
  | zero => intro x c; simp [pr]
  | succ s ih =>
    intro x c
    rw [pr_succ, pr_succ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, cc, fn_apply, map_sum, ih]

lemma cc_map (f : R →+* S) (v ℓ : ℕ → ℕ × ℕ → R) (s : ℕ) :
    f (cc bx v ℓ s) = cc bx (fun a b => f (v a b)) (fun a b => f (ℓ a b)) s := by
  simp only [cc, fn_apply, map_sum, map_mul, pr_map]

lemma pr_kill (v ℓ : ℕ → ℕ × ℕ → R) : ∀ s j, 1 ≤ j → j ≤ s → pr bx v ℓ s (v j) = 0 := by
  intro s
  induction s with
  | zero => intro j h1 h2; omega
  | succ s ih =>
    intro j h1 h2
    rw [pr_succ]
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · subst h; exact sub_self _
    · rw [ih j h1 (by omega)]; simp

lemma pr_supp (v ℓ : ℕ → ℕ × ℕ → R) (c : ℕ × ℕ) : ∀ s x, x c = 0 → (∀ j, 1 ≤ j → j ≤ s → v j c = 0) → pr bx v ℓ s x c = 0 := by
  intro s
  induction s with
  | zero => intro x h _; simpa [pr] using h
  | succ s ih =>
    intro x h h2
    rw [pr_succ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [ih x h (fun j h3 h4 => h2 j h3 (by omega)), ih _ (h2 (s + 1) (by omega) le_rfl) (fun j h3 h4 => h2 j h3 (by omega))]; ring

lemma pr_congr (v ℓ ℓ' : ℕ → ℕ × ℕ → R) : ∀ s, (∀ j, j ≤ s → ℓ j = ℓ' j) → pr bx v ℓ s = pr bx v ℓ' s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih => intro h; simp only [pr, ih (fun j hj => h j (by omega)), h (s + 1) le_rfl]
end Param

lemma pr_ker (bx : Finset (ℕ × ℕ)) (v ℓ : ℕ → ℕ × ℕ → ℂ) : ∀ s x, (∀ t, t < s → cc bx v ℓ t ≠ 0) → pr bx v ℓ s x = 0 →
    ∃ β : ℕ → ℂ, x = ∑ j ∈ Icc 1 s, β j • v j := by
  intro s
  induction s with
  | zero => intro x _ h; exact ⟨0, by simpa [pr] using h⟩
  | succ s ih =>
    intro x hc hx
    have h0 := hc s (by omega)
    rw [pr_succ, ← map_smul, ← map_smul, ← map_sub] at hx
    obtain ⟨β, hβ⟩ := ih _ (fun t ht => hc t (by omega)) hx
    refine ⟨fun j => (cc bx v ℓ s)⁻¹ * (if j = s + 1 then fn bx (ℓ (s + 1)) (pr bx v ℓ s x) else β j), ?_⟩
    rw [sum_Icc_succ_top (by omega)]
    beta_reduce
    rw [if_pos rfl]
    have h1 : ∑ j ∈ Icc 1 s, ((cc bx v ℓ s)⁻¹ * (if j = s + 1 then fn bx (ℓ (s + 1)) (pr bx v ℓ s x) else β j)) • v j
        = (cc bx v ℓ s)⁻¹ • ∑ j ∈ Icc 1 s, β j • v j := by
      rw [smul_sum]; apply sum_congr rfl; intro j hj
      rw [mem_Icc] at hj
      rw [if_neg (by omega), smul_smul]
    rw [h1, ← hβ, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_smul, sub_add_cancel]

lemma pr_proj (bx : Finset (ℕ × ℕ)) (v ℓ : ℕ → ℕ × ℕ → ℂ) : ∀ s x, (∀ t, t < s → cc bx v ℓ t = 1) →
    ∃ β : ℕ → ℂ, pr bx v ℓ s x = x + ∑ j ∈ Icc 1 s, β j • v j := by
  intro s
  induction s with
  | zero => intro x _; exact ⟨0, by simp [pr]⟩
  | succ s ih =>
    intro x hc
    obtain ⟨β, hβ⟩ := ih x (fun t ht => hc t (by omega))
    obtain ⟨β', hβ'⟩ := ih (v (s + 1)) (fun t ht => hc t (by omega))
    rw [pr_succ, hc s (by omega), one_smul]
    set e := fn bx (ℓ (s + 1)) (pr bx v ℓ s x)
    refine ⟨fun j => if j = s + 1 then -e else β j - e * β' j, ?_⟩
    rw [sum_Icc_succ_top (by omega)]
    beta_reduce
    rw [if_pos rfl]
    have h1 : ∑ j ∈ Icc 1 s, (if j = s + 1 then -e else β j - e * β' j) • v j = ∑ j ∈ Icc 1 s, β j • v j - e • ∑ j ∈ Icc 1 s, β' j • v j := by
      rw [smul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro j hj
      rw [mem_Icc] at hj
      rw [if_neg (by omega), sub_smul, smul_smul]
    rw [h1, hβ, hβ', smul_add, neg_smul]; abel

/-- a finite box which contains all coordinates in use -/
def bxx (n m : ℕ) : Finset (ℕ × ℕ) := range (m + 1) ×ˢ range (n + 1)

lemma InK_bxx (D : Moves n m r) {j i k : ℕ} (hj : j ≤ m) (h : InK n m r j i k) : (i, k) ∈ bxx n m := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds D hj
  have := D.range j h1 hj
  simp only [bxx, mem_product, mem_range]; unfold b at h3; omega

lemma vv_supp (D : Moves n m r) (α γ : ℕ → ℕ → ℂ) : ∀ j, 1 ≤ j → j ≤ m → ∀ c : ℕ × ℕ, ¬ InK n m r j c.1 c.2 → vv n m r α γ j c = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rintro h1 h2 ⟨i, k⟩ hc
    rw [vv, if_neg, zero_add]
    · apply sum_eq_zero; intro l _
      split_ifs with h3 h4
      · have hl := lam_lt (n := n) (m := m) (r := r) h1
        rw [ih l.1 l.2 h3.1 (by have := l.2; omega), mul_zero]
        intro hK
        apply hc
        have h5 := InK.step j (i - 1) k h1 (hK.mono D _ h3.2 (by omega))
        simp only at h4
        rwa [Nat.sub_add_cancel h4] at h5
      · simp
      · rfl
    · rintro ⟨h3, h4, h5⟩
      simp only at h3 h4 h5
      subst h3; exact hc (.base j k h1 h4 h5)

lemma vv_supp' (D : Moves n m r) (α γ : ℕ → ℕ → ℂ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) {c : ℕ × ℕ} (hc : c ∉ bxx n m) :
    vv n m r α γ j c = 0 := vv_supp D α γ j h1 h2 c (fun h => hc (InK_bxx D h2 h))

lemma Tz_apply (v : Vec) (c : ℕ × ℕ) : (Tz v) c = if 1 ≤ c.1 then v (c.1 - 1, c.2) else 0 := by
  unfold Tz; rw [Finsupp.lmapDomain_apply]
  obtain ⟨i, k⟩ := c
  split_ifs with h
  · simp only at h
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hinj : Function.Injective (fun a : ℕ × ℕ => (a.1 + 1, a.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h; simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
    exact Finsupp.mapDomain_apply' Set.univ v (Set.subset_univ _) hinj.injOn (a := (i, k)) (Set.mem_univ _)
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨⟨a, b⟩, h2⟩
    simp only [Prod.mk.injEq] at h2 h; omega

/-- the recursion for `v_j`, as an identity in `V` -/
lemma vv_expand (α γ : ℕ → ℕ → ℂ) {j : ℕ} (h1 : 1 ≤ j) (u : ℕ → Vec) (hu : ∀ l, 1 ≤ l → l ≤ lam n m r j → ⇑(u l) = vv n m r α γ l) :
    vv n m r α γ j = ⇑(∑ k ∈ Icc 1 (b n r j + 1), α j k • (Finsupp.single (0, k) 1 : Vec) + ∑ l ∈ Icc 1 (lam n m r j), γ j l • Tz (u l)) := by
  funext c
  rw [vv, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  congr 1
  · obtain ⟨i, k⟩ := c
    simp only [Finsupp.smul_apply, single_apply_old, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [sum_eq_single k]
      · rw [if_pos ⟨h.1.symm, rfl⟩]
      · intro k' _ hk; rw [if_neg (fun h' => hk h'.2)]
      · intro hk; exact absurd (mem_Icc.2 h.2) hk
    · symm; apply sum_eq_zero; intro k' hk'
      rw [if_neg]
      rintro ⟨h2, h3⟩
      rw [mem_Icc] at hk'
      exact h ⟨h2.symm, by omega, by omega⟩
  · have hl := lam_lt (n := n) (m := m) (r := r) h1
    rw [Fin.sum_univ_eq_sum_range (fun l => if 1 ≤ l ∧ l ≤ lam n m r j then
      γ j l * (if 1 ≤ c.1 then vv n m r α γ l (c.1 - 1, c.2) else 0) else 0) j, ← sum_filter]
    have : ({l ∈ range j | 1 ≤ l ∧ l ≤ lam n m r j} : Finset ℕ) = Icc 1 (lam n m r j) := by
      ext l; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [this]
    apply sum_congr rfl; intro l hl2
    rw [mem_Icc] at hl2
    rw [Finsupp.smul_apply, Tz_apply, hu l hl2.1 hl2.2, smul_eq_mul]

lemma pair_eq (φ : Pt) (p : ℕ) (v : Vec) (hv : ∀ c, c ∉ bxx n m → v c = 0) :
    pair φ p v = fn (bxx n m) (fun c => φ (p, c.1, c.2)) v := by
  unfold pair
  rw [Finsupp.linearCombination_apply, fn_apply, Finsupp.sum_of_support_subset v (s := bxx n m)]
  · apply sum_congr rfl; intro c _; rw [smul_eq_mul, mul_comm]
  · intro c hc; by_contra h; exact (Finsupp.mem_support_iff.1 hc) (hv c h)
  · intro c _; simp

/-- the polynomial parametrization of `M_w` -/
def Ph {R : Type*} [CommRing R] (n m : ℕ) (r : ℕ → ℕ) (α γ : ℕ → ℕ → R) (ℓ ψ : ℕ → ℕ × ℕ → R) : Idx → R := fun c =>
  if c ∈ Aw n m r then
    fn (bxx n m) (ψ c.1) (pr (bxx n m) (vv n m r α γ) ℓ (J n m r c.1) (fun e => if e = (c.2.1, c.2.2) then 1 else 0)) else 0

lemma Ph_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (α γ : ℕ → ℕ → R) (ℓ ψ : ℕ → ℕ × ℕ → R) (c : Idx) :
    f (Ph n m r α γ ℓ ψ c) = Ph n m r (fun a b => f (α a b)) (fun a b => f (γ a b)) (fun a b => f (ℓ a b)) (fun a b => f (ψ a b)) c := by
  unfold Ph
  split_ifs
  · rw [fn_apply, fn_apply, map_sum]
    apply sum_congr rfl; intro e _
    rw [map_mul, pr_map]
    have h1 : (fun a b => f (vv n m r α γ a b)) = vv n m r (fun a b => f (α a b)) (fun a b => f (γ a b)) := by
      funext a b; exact vv_map f α γ a b
    have h2 : (fun e : ℕ × ℕ => f (if e = (c.2.1, c.2.2) then (1:R) else 0)) = fun e => if e = (c.2.1, c.2.2) then (1:S) else 0 := by
      funext e; split_ifs <;> simp
    rw [h1, h2]
  · simp

lemma flag_fin {W : ℕ → Submodule ℂ Vec} (hW : IsFlag n m r W) {j : ℕ} (hj : j ≤ m) : Module.Finite ℂ (W j) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; rw [hW.zero]; infer_instance
  · have h1 : 0 < Module.finrank ℂ (W j) := by rw [hW.dim j hj]; exact h
    exact FiniteDimensional.of_finrank_pos (K := ℂ) (V := W j) h1

theorem param_of_mem (D : Moves n m r) {φ : Pt} (hφ : φ ∈ Mw n m r) : ∃ (α γ : ℕ → ℕ → ℂ) (ℓ ψ : ℕ → ℕ × ℕ → ℂ),
    (∀ s, s < m → cc (bxx n m) (vv n m r α γ) ℓ s = 1) ∧ φ = Ph n m r α γ ℓ ψ := by
  classical
  obtain ⟨hsp, W, hW, hvan⟩ := hφ
  have hex : ∀ j, 1 ≤ j → j ≤ m → ∃ v ∈ W j, v ∉ W (j - 1) := by
    intro j h1 h2
    by_contra hcon; push_neg at hcon
    haveI := flag_fin hW (show j - 1 ≤ m by omega)
    have := Submodule.finrank_mono (show W j ≤ W (j - 1) from hcon)
    rw [hW.dim j h2, hW.dim (j - 1) (by omega)] at this; omega
  choose! w hw1 hw2 using hex
  have hspan : ∀ j, j ≤ m → ∀ x ∈ W j, ∃ β : ℕ → ℂ, x = ∑ l ∈ Icc 1 j, β l • w l := by
    intro j
    induction j with
    | zero => intro _ x hx; rw [hW.zero, Submodule.mem_bot] at hx; exact ⟨0, by simpa using hx⟩
    | succ j ih =>
      intro hj x hx
      haveI := flag_fin hW hj
      haveI := flag_fin hW (show j ≤ m by omega)
      have hle : W j ⊔ Submodule.span ℂ {w (j + 1)} ≤ W (j + 1) :=
        sup_le (hW.mono j (by omega)) ((Submodule.span_singleton_le_iff_mem _ _).2 (hw1 (j + 1) (by omega) hj))
      have hlt : W j < W j ⊔ Submodule.span ℂ {w (j + 1)} := by
        refine lt_of_le_of_ne le_sup_left (fun h => hw2 (j + 1) (by omega) hj ?_)
        rw [Nat.add_sub_cancel, h]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hW.dim (j + 1) hj]; rw [hW.dim j (by omega)] at hfr; omega)
      rw [← heq] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      obtain ⟨β, rfl⟩ := ih (by omega) y hy
      refine ⟨fun l => if l = j + 1 then t else β l, ?_⟩
      rw [sum_Icc_succ_top (by omega)]
      beta_reduce
      rw [if_pos rfl]
      congr 1
      apply sum_congr rfl; intro l hl; rw [mem_Icc] at hl; rw [if_neg (by omega)]
  have hcoef : ∀ j, 1 ≤ j → j ≤ m → ∃ p : (ℕ → ℂ) × (ℕ → ℂ),
      w j = ∑ k ∈ Icc 1 (b n r j + 1), p.1 k • (Finsupp.single (0, k) 1 : Vec) + ∑ l ∈ Icc 1 (lam n m r j), p.2 l • Tz (w l) := by
    intro j h1 h2
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hW.inc j h1 h2 (hw1 j h1 h2))
    obtain ⟨y', hy', rfl⟩ := hy
    have hl := lam_lt (n := n) (m := m) (r := r) h1
    obtain ⟨β, rfl⟩ := hspan _ (by omega) y' hy'
    refine ⟨(fun k => x (0, k), β), ?_⟩
    rw [← hxy, map_sum]
    simp only [map_smul]
    congr 1
    ext ⟨i, k⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, single_apply_old, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : i = 0 ∧ 1 ≤ k ∧ k ≤ b n r j + 1
    · obtain ⟨rfl, h3⟩ := h
      rw [sum_eq_single k]
      · simp
      · intro k' _ hk; rw [if_neg (fun h' => hk h'.2)]
      · intro hk; exact absurd (mem_Icc.2 h3) hk
    · have h0 : x (i, k) = 0 := by
        by_contra hne
        have := (Finsupp.mem_supported ℂ x).1 hx (Finsupp.mem_support_iff.2 hne)
        exact h this
      rw [h0]; symm; apply sum_eq_zero; intro k' hk'
      rw [mem_Icc] at hk'
      rw [if_neg]
      rintro ⟨h3, h4⟩; exact h ⟨h3.symm, by omega, by omega⟩
  choose! cf hcf using hcoef
  set α : ℕ → ℕ → ℂ := fun j => (cf j).1 with hα
  set γ : ℕ → ℕ → ℂ := fun j => (cf j).2 with hγ
  have hvw : ∀ j, 1 ≤ j → j ≤ m → ⇑(w j) = vv n m r α γ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hl := lam_lt (n := n) (m := m) (r := r) h1
      rw [vv_expand α γ h1 w (fun l h3 h4 => ih l (by omega) h3 (by omega))]
      exact congrArg _ (hcf j h1 h2)
  set v := vv n m r α γ with hv
  have hℓ : ∀ s, s ≤ m → ∃ ℓ : ℕ → ℕ × ℕ → ℂ, ∀ t, t < s → cc (bxx n m) v ℓ t = 1 := by
    intro s
    induction s with
    | zero => intro _; exact ⟨fun _ _ => 0, fun t ht => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨ℓ, hℓ⟩ := ih (by omega)
      have hne : pr (bxx n m) v ℓ s (v (s + 1)) ≠ 0 := by
        intro h0
        obtain ⟨β, hβ⟩ := pr_ker (bxx n m) v ℓ s _ (fun t ht => by rw [hℓ t ht]; exact one_ne_zero) h0
        apply hw2 (s + 1) (by omega) hs
        rw [Nat.add_sub_cancel]
        have : w (s + 1) = ∑ j ∈ Icc 1 s, β j • w j := by
          apply DFunLike.coe_injective
          show ⇑(w (s + 1)) = ⇑(∑ j ∈ Icc 1 s, β j • w j)
          rw [hvw (s + 1) (by omega) hs, hβ, Finsupp.coe_finsetSum]
          apply sum_congr rfl; intro j hj; rw [mem_Icc] at hj
          rw [Finsupp.coe_smul, hvw j hj.1 (by omega)]
        rw [this]
        apply Submodule.sum_mem; intro j hj; rw [mem_Icc] at hj
        exact Submodule.smul_mem _ _ (flag_mono hW hj.2 (by omega) (hw1 j hj.1 (by omega)))
      obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
      have hcb : c ∈ bxx n m := by
        by_contra hcb
        exact hc (pr_supp _ v ℓ c s _ (vv_supp' D α γ (by omega) hs hcb) (fun j h1 h2 => vv_supp' D α γ h1 (by omega) hcb))
      refine ⟨Function.update ℓ (s + 1) (fun e => if e = c then (pr (bxx n m) v ℓ s (v (s + 1)) c)⁻¹ else 0), fun t ht => ?_⟩
      have hpr : ∀ t, t ≤ s → pr (bxx n m) v (Function.update ℓ (s + 1) (fun e => if e = c then (pr (bxx n m) v ℓ s (v (s + 1)) c)⁻¹ else 0)) t
          = pr (bxx n m) v ℓ t := fun t ht => pr_congr _ v _ _ t (fun j hj => Function.update_of_ne (by omega) _ _)
      unfold cc
      rw [hpr t (by omega)]
      rcases Nat.lt_or_ge t s with h | h
      · rw [Function.update_of_ne (by omega)]; exact hℓ t h
      · have : t = s := by omega
        subst this
        rw [Function.update_self, fn_apply, sum_eq_single c]
        · rw [if_pos rfl]; exact inv_mul_cancel₀ hc
        · intro e _ he; rw [if_neg he, zero_mul]
        · intro h; exact absurd hcb h
  obtain ⟨ℓ, hℓ⟩ := hℓ m le_rfl
  refine ⟨α, γ, ℓ, fun p c => φ (p, c.1, c.2), hℓ, ?_⟩
  funext ⟨p, i, k⟩
  unfold Ph
  split_ifs with hA
  · rw [mem_Aw D] at hA
    have hJ := J_le (n := n) (m := m) (r := r) p
    obtain ⟨β, hβ⟩ := pr_proj (bxx n m) v ℓ (J n m r p) (fun e => if e = (i, k) then 1 else 0) (fun t ht => hℓ t (by omega))
    rw [hβ, map_add, map_sum, sum_eq_zero, add_zero, fn_apply, sum_eq_single (i, k)]
    · simp
    · intro e _ he; rw [if_neg he, mul_zero]
    · intro h; exact absurd (InK_bxx D hJ hA.2.2) h
    · intro j hj
      rw [mem_Icc] at hj
      have h3 : j ≤ m := by omega
      rw [map_smul, ← hvw j hj.1 h3, ← pair_eq φ p (w j) (fun c hc => by rw [hvw j hj.1 h3]; exact vv_supp' D α γ hj.1 h3 hc),
        hvan p hA.1 hA.2.1 _ (flag_mono hW hj.2 hJ (hw1 j hj.1 h3)), smul_zero]
  · exact hsp _ hA

lemma mem_of_param (D : Moves n m r) (α γ : ℕ → ℕ → ℂ) (ℓ ψ : ℕ → ℕ × ℕ → ℂ)
    (hc : ∀ s, s < m → cc (bxx n m) (vv n m r α γ) ℓ s ≠ 0) : Ph n m r α γ ℓ ψ ∈ Mw n m r := by
  classical
  set v := vv n m r α γ with hv
  let w : ℕ → Vec := fun j => ∑ c ∈ bxx n m, Finsupp.single c (v j c)
  have hw : ∀ j, 1 ≤ j → j ≤ m → ⇑(w j) = v j := by
    intro j h1 h2
    funext c
    show (∑ e ∈ bxx n m, Finsupp.single e (v j e)) c = v j c
    rw [Finsupp.finsetSum_apply]
    by_cases hcb : c ∈ bxx n m
    · rw [sum_eq_single c]
      · simp
      · intro e _ he; rw [single_apply_old, if_neg he]
      · intro h; exact absurd hcb h
    · rw [show v j c = 0 from vv_supp' D α γ h1 h2 hcb]
      apply sum_eq_zero; intro e he
      rw [single_apply_old, if_neg]
      rintro rfl; exact hcb he
  let W : ℕ → Submodule ℂ Vec := fun j => Submodule.span ℂ (Set.range fun i : Fin j => w (i.1 + 1))
  have hwW : ∀ j l, 1 ≤ l → l ≤ j → w l ∈ W j := fun j l h1 h2 =>
    Submodule.subset_span ⟨⟨l - 1, by omega⟩, by simp only; rw [Nat.sub_add_cancel h1]⟩
  have hWle : ∀ j (S : Submodule ℂ Vec), (∀ l, 1 ≤ l → l ≤ j → w l ∈ S) → W j ≤ S := by
    intro j S h
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h _ (by omega) i.2
  have hker : ∀ j, j ≤ m → ∀ x ∈ W j, pr (bxx n m) v ℓ j ⇑x = 0 := by
    intro j hj x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      have := i.2
      show pr (bxx n m) v ℓ j ⇑(w (i.1 + 1)) = 0
      rw [hw (i.1 + 1) (by omega) (by omega)]
      exact pr_kill _ v ℓ j _ (by omega) (by omega)
    | zero => rw [Finsupp.coe_zero, map_zero]
    | add x y _ _ h1 h2 => rw [Finsupp.coe_add, map_add, h1, h2, add_zero]
    | smul t x _ h1 => rw [Finsupp.coe_smul, map_smul, h1, smul_zero]
  have hLI : ∀ j, j ≤ m → LinearIndependent ℂ (fun i : Fin j => w (i.1 + 1)) := by
    intro j
    induction j with
    | zero => intro _; exact linearIndependent_empty_type
    | succ j ih =>
      intro hj
      rw [linearIndependent_finSucc']
      refine ⟨ih (by omega), fun hmem => ?_⟩
      have h1 : w (j + 1) ∈ W j := hmem
      have h2 := hker j (by omega) _ h1
      rw [hw (j + 1) (by omega) hj] at h2
      apply hc j (by omega)
      unfold cc; rw [h2, map_zero]
  have hflag : IsFlag n m r W := by
    refine ⟨?_, fun j hj => hWle j _ (fun l h1 h2 => hwW _ l h1 (by omega)), ?_, ?_⟩
    · show Submodule.span ℂ (Set.range fun i : Fin 0 => w (i.1 + 1)) = ⊥
      rw [Set.range_eq_empty, Submodule.span_empty]
    · intro j hj
      show Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin j => w (i.1 + 1))) = j
      rw [finrank_span_eq_card (hLI j hj), Fintype.card_fin]
    · intro j h1 h2
      apply hWle; intro l h3 h4
      have hl := lam_lt (n := n) (m := m) (r := r) h3
      have h5 : w l = ∑ k ∈ Icc 1 (b n r l + 1), α l k • (Finsupp.single (0, k) 1 : Vec) + ∑ t ∈ Icc 1 (lam n m r l), γ l t • Tz (w t) := by
        apply DFunLike.coe_injective
        show ⇑(w l) = _
        rw [hw l h3 (by omega)]
        exact vv_expand α γ h3 w (fun t h6 h7 => hw t h6 (by omega))
      rw [h5]
      apply Submodule.add_mem_sup
      · apply Submodule.sum_mem; intro k hk; rw [mem_Icc] at hk
        apply Submodule.smul_mem; unfold E
        have := b_mono D h3 h4 h2
        exact Finsupp.single_mem_supported _ _ ⟨rfl, hk.1, by omega⟩
      · apply Submodule.sum_mem; intro t ht; rw [mem_Icc] at ht
        apply Submodule.smul_mem
        have := lam_mono (n := n) (m := m) (r := r) h4
        exact Submodule.mem_map_of_mem (hwW _ t ht.1 (by omega))
  refine ⟨fun c hc' => if_neg hc', W, hflag, ?_⟩
  intro p hp1 hp2 x hx
  have hJ := J_le (n := n) (m := m) (r := r) p
  have hle : W (J n m r p) ≤ LinearMap.ker (pair (Ph n m r α γ ℓ ψ) p) := by
    apply hWle; intro l h1 h2
    have h3 : l ≤ m := by omega
    rw [LinearMap.mem_ker, pair_eq _ p (w l) (fun c hc' => by rw [hw l h1 h3]; exact vv_supp' D α γ h1 h3 hc'), hw l h1 h3, fn_apply]
    have hterm : ∀ c ∈ bxx n m, Ph n m r α γ ℓ ψ (p, c.1, c.2) * v l c =
        v l c * fn (bxx n m) (ψ p) (pr (bxx n m) v ℓ (J n m r p) (fun e => if e = c then 1 else 0)) := by
      rintro ⟨i, k⟩ _
      by_cases hK : InK n m r l i k
      · have hA : (p, i, k) ∈ Aw n m r := (mem_Aw D).2 ⟨hp1, hp2, hK.mono D _ h2 hJ⟩
        unfold Ph; rw [if_pos hA]; exact mul_comm _ _
      · rw [show v l (i, k) = 0 from vv_supp D α γ l h1 h3 (i, k) hK]; ring
    rw [sum_congr rfl hterm]
    have hsum : v l = ∑ c ∈ bxx n m, v l c • (fun e => if e = c then (1:ℂ) else 0) := by
      funext e
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases he : e ∈ bxx n m
      · rw [sum_eq_single e]
        · rw [if_pos rfl]
        · intro c _ hce; rw [if_neg (Ne.symm hce)]
        · intro h; exact absurd he h
      · rw [show v l e = 0 from vv_supp' D α γ h1 h3 he]
        symm; apply sum_eq_zero; intro c hcb; rw [if_neg]; rintro rfl; exact he hcb
    have h0 : fn (bxx n m) (ψ p) (pr (bxx n m) v ℓ (J n m r p) (v l)) = 0 := by
      rw [pr_kill _ v ℓ _ l h1 h2, map_zero]
    rw [hsum, map_sum, map_sum] at h0
    refine Eq.trans ?_ h0
    apply sum_congr rfl; intro c _
    rw [map_smul, map_smul, smul_eq_mul]
  exact hle hx

/-- there is a flag in `Y` -/
lemma flag_exists (D : Moves n m r) : ∃ W, IsFlag n m r W := by
  classical
  let base : ℕ → Finset (ℕ × ℕ) := fun j => (Icc 1 (b n r j + 1)).image fun k => (0, k)
  let sh : ℕ × ℕ → ℕ × ℕ := fun a => (a.1 + 1, a.2)
  have hshinj : Function.Injective sh := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simp only [sh, Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  have hdb : ∀ j, 1 ≤ j → j ≤ m → j ≤ b n r j + 1 + lam n m r j := by
    intro j h1 h2
    by_contra hcon
    have : lam n m r j + 1 ≤ lam n m r j := by
      calc lam n m r j + 1 = #(Icc 1 (lam n m r j + 1)) := by rw [Nat.card_Icc]; omega
        _ ≤ _ := by
          apply card_le_card; intro x hx
          rw [mem_Icc] at hx
          rw [mem_filter, mem_Icc]
          have := b_mono D hx.1 (show x ≤ j by omega) h2
          exact ⟨⟨hx.1, by omega⟩, by omega⟩
    omega
  have key : ∀ j, j ≤ m → ∃ S : ℕ → Finset (ℕ × ℕ), (∀ t, t ≤ j → #(S t) = t) ∧ (∀ t, t < j → S t ⊆ S (t + 1)) ∧
      ∀ t, 1 ≤ t → t ≤ j → S t ⊆ base t ∪ (S (lam n m r t)).image sh := by
    intro j
    induction j with
    | zero => intro _; exact ⟨fun _ => ∅, fun t ht => by simp; omega, fun t ht => by omega, fun t h1 h2 => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨S, h1, h2, h3⟩ := ih (by omega)
      have hmono : ∀ s t, s ≤ t → t ≤ j → S s ⊆ S t := by
        intro s t hst
        induction t, hst using Nat.le_induction with
        | base => intro _; exact Subset.rfl
        | succ t _ ih2 => intro ht; exact (ih2 (by omega)).trans (h2 t (by omega))
      have hl := lam_lt (n := n) (m := m) (r := r) (show 1 ≤ j + 1 by omega)
      let Av := base (j + 1) ∪ (S (lam n m r (j + 1))).image sh
      have hcard : j + 1 ≤ #Av := by
        have hdis : Disjoint (base (j + 1)) ((S (lam n m r (j + 1))).image sh) := by
          rw [disjoint_left]; intro a ha hb
          simp only [base, sh, mem_image] at ha hb
          obtain ⟨k, _, rfl⟩ := ha
          obtain ⟨a, _, h⟩ := hb
          simp only [Prod.mk.injEq] at h; omega
        show _ ≤ #(base (j + 1) ∪ (S (lam n m r (j + 1))).image sh)
        rw [card_union_of_disjoint hdis, card_image_of_injective _ hshinj, h1 _ (by omega)]
        have : #(base (j + 1)) = b n r (j + 1) + 1 := by
          show #((Icc 1 (b n r (j + 1) + 1)).image fun k => ((0, k) : ℕ × ℕ)) = _
          rw [card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).2), Nat.card_Icc]; omega
        rw [this]; exact hdb (j + 1) (by omega) hj
      have hSj : S j ⊆ Av := by
        rcases Nat.eq_zero_or_pos j with h | h
        · have := h1 j le_rfl; rw [h] at this ⊢; rw [card_eq_zero.1 this]; exact empty_subset _
        · refine (h3 j h le_rfl).trans (union_subset_union ?_ ?_)
          · apply image_subset_image; apply Icc_subset_Icc_right
            have := b_mono D h (show j ≤ j + 1 by omega) hj; omega
          · apply image_subset_image; exact hmono _ _ (lam_mono (by omega)) (by omega)
      obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ Av, x ∉ S j := by
        by_contra hcon; push_neg at hcon
        have := card_le_card (show Av ⊆ S j from hcon)
        rw [h1 j le_rfl] at this; omega
      have hu : ∀ t, t ≤ j → Function.update S (j + 1) (insert x (S j)) t = S t := fun t ht => Function.update_of_ne (by omega) _ _
      have hu1 : Function.update S (j + 1) (insert x (S j)) (j + 1) = insert x (S j) := Function.update_self _ _ _
      refine ⟨Function.update S (j + 1) (insert x (S j)), fun t ht => ?_, fun t ht => ?_, fun t h4 h5 => ?_⟩
      · rcases Nat.eq_or_lt_of_le ht with h | h
        · rw [h, hu1, card_insert_of_notMem hx2, h1 j le_rfl]
        · rw [hu t (by omega)]; exact h1 t (by omega)
      · rcases Nat.eq_or_lt_of_le (show t ≤ j by omega) with h | h
        · rw [h, hu1, hu j le_rfl]; exact subset_insert _ _
        · rw [hu t (by omega), hu (t + 1) (by omega)]; exact h2 t h
      · have hlt := lam_lt (n := n) (m := m) (r := r) h4
        rw [hu (lam n m r t) (by omega)]
        rcases Nat.eq_or_lt_of_le h5 with h | h
        · rw [h, hu1]; exact insert_subset hx1 hSj
        · rw [hu t (by omega)]; exact h3 t h4 (by omega)
  obtain ⟨S, h1, h2, h3⟩ := key m le_rfl
  refine ⟨fun j => Finsupp.supported ℂ ℂ (S j : Set (ℕ × ℕ)), ?_, ?_, ?_, ?_⟩
  · show Finsupp.supported ℂ ℂ (S 0 : Set (ℕ × ℕ)) = ⊥
    rw [card_eq_zero.1 (h1 0 (by omega)), coe_empty, Finsupp.supported_empty]
  · intro j hj; exact Finsupp.supported_mono (coe_subset.2 (h2 j hj))
  · intro j hj
    show Module.finrank ℂ (Finsupp.supported ℂ ℂ (S j : Set (ℕ × ℕ))) = j
    rw [(Finsupp.supportedEquivFinsupp (S j : Set (ℕ × ℕ))).finrank_eq, Module.finrank_finsupp_self]
    simpa using h1 j hj
  · intro j h4 h5
    refine (Finsupp.supported_mono (coe_subset.2 (h3 j h4 h5))).trans ?_
    rw [coe_union, Finsupp.supported_union]
    apply sup_le_sup
    · apply Finsupp.supported_mono
      intro a ha
      simp only [base, coe_image, Set.mem_image, coe_Icc, Set.mem_Icc] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      exact ⟨rfl, hk.1, hk.2⟩
    · unfold Tz; rw [Finsupp.lmapDomain_supported, coe_image]

/-- **`M_w` is irreducible.** -/
theorem Mw_irred (D : Moves n m r) : Irred (Mw n m r) := by
  let Par := (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let αX : ℕ → ℕ → MvPolynomial Par ℂ := fun a b => MvPolynomial.X (Sum.inl (a, b))
  let γX : ℕ → ℕ → MvPolynomial Par ℂ := fun a b => MvPolynomial.X (Sum.inr (Sum.inl (a, b)))
  let ℓX : ℕ → ℕ × ℕ → MvPolynomial Par ℂ := fun a c => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (a, c))))
  let ψX : ℕ → ℕ × ℕ → MvPolynomial Par ℂ := fun a c => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (a, c))))
  let Φ : Idx → MvPolynomial Par ℂ := Ph n m r αX γX ℓX ψX
  let g : MvPolynomial Par ℂ := ∏ s ∈ range m, cc (bxx n m) (vv n m r αX γX) ℓX s
  have hΦ : ∀ (a : Par → ℂ) c, MvPolynomial.eval a (Φ c) = Ph n m r (fun i j => a (Sum.inl (i, j))) (fun i j => a (Sum.inr (Sum.inl (i, j))))
      (fun i c => a (Sum.inr (Sum.inr (Sum.inl (i, c))))) (fun i c => a (Sum.inr (Sum.inr (Sum.inr (i, c))))) c := by
    intro a c
    rw [Ph_map (MvPolynomial.eval a)]
    simp only [αX, γX, ℓX, ψX, MvPolynomial.eval_X]
  have hg : ∀ (a : Par → ℂ), MvPolynomial.eval a g = ∏ s ∈ range m, cc (bxx n m) (vv n m r (fun i j => a (Sum.inl (i, j)))
      (fun i j => a (Sum.inr (Sum.inl (i, j))))) (fun i c => a (Sum.inr (Sum.inr (Sum.inl (i, c))))) s := by
    intro a
    show MvPolynomial.eval a (∏ s ∈ range m, cc (bxx n m) (vv n m r αX γX) ℓX s) = _
    rw [map_prod]
    apply prod_congr rfl; intro s _
    rw [cc_map]
    have : (fun i c => MvPolynomial.eval a (vv n m r αX γX i c)) = vv n m r (fun i j => a (Sum.inl (i, j))) (fun i j => a (Sum.inr (Sum.inl (i, j)))) := by
      funext i c; rw [vv_map (MvPolynomial.eval a)]; simp only [αX, γX, MvPolynomial.eval_X]
    rw [this]; simp only [ℓX, MvPolynomial.eval_X]
  have hset : Mw n m r = {φ : Pt | ∃ a, MvPolynomial.eval a g ≠ 0 ∧ φ = fun c => MvPolynomial.eval a (Φ c)} := by
    ext φ
    constructor
    · intro hφ
      obtain ⟨α, γ, ℓ, ψ, h1, h2⟩ := param_of_mem D hφ
      refine ⟨Sum.elim (fun c => α c.1 c.2) (Sum.elim (fun c => γ c.1 c.2) (Sum.elim (fun c => ℓ c.1 c.2) (fun c => ψ c.1 c.2))), ?_, ?_⟩
      · rw [hg]; simp only [Sum.elim_inl, Sum.elim_inr]
        rw [prod_congr rfl (fun s hs => h1 s (mem_range.1 hs))]; simp
      · funext c; rw [hΦ, h2]; simp only [Sum.elim_inl, Sum.elim_inr]
    · rintro ⟨a, h1, rfl⟩
      rw [hg] at h1
      have := mem_of_param D _ _ _ (fun i c => a (Sum.inr (Sum.inr (Sum.inr (i, c))))) (fun s hs => prod_ne_zero_iff.1 h1 s (mem_range.2 hs))
      convert this using 1
      funext c; exact hΦ a c
  obtain ⟨W, hW⟩ := flag_exists D
  have h0 : (fun _ => 0 : Pt) ∈ Mw n m r := by
    refine ⟨fun _ _ => rfl, W, hW, fun p _ _ v _ => ?_⟩
    unfold pair; rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  rw [hset] at h0 ⊢
  obtain ⟨a₀, ha₀, _⟩ := h0
  exact irred_image Φ g a₀ ha₀

/-- the closure of `M_w` (which is `M_w` itself, as `Y` is projective; this is not needed here) -/
def MwBar (n m : ℕ) (r : ℕ → ℕ) : Set Pt := clos (Mw n m r)

theorem MwBar_var (D : Moves n m r) : IsVar (Aw n m r) (MwBar n m r) := by
  refine ⟨clos_closed _, ⟨(Mw_irred D).1.mono (subset_clos _), fun C₁ C₂ h₁ h₂ h => ?_⟩, clos_subset (space_closed _) (fun φ hφ => hφ.1)⟩
  exact ((Mw_irred D).2 C₁ C₂ h₁ h₂ ((subset_clos _).trans h)).imp (clos_subset h₁) (clos_subset h₂)

theorem MwBar_stable (D : Moves n m r) : Stable (Aw n m r) (MwBar n m r) := by
  intro h g hi φ hφ
  have h1 : Mw n m r ⊆ {φ | act (Aw n m r) h g φ ∈ MwBar n m r} := fun φ hφ => subset_clos _ (Mw_stable D h g hi φ hφ)
  exact clos_subset (act_closed _ h g (clos_closed _)) h1 hφ

/-! ## The weight `F_w` and the coefficient 1 -/

/-- the integrand `∏_j ∏_{λ_j < i < j} (ζ_j - ζ_i) ∏_{p ≤ q_j} (x_p + ζ_j)`; here `inl p` is `x_p` and `inr j` is `ζ_j` -/
def integrand (n m : ℕ) (r : ℕ → ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  ∏ j ∈ Icc 1 m, ((∏ i ∈ Ico (lam n m r j + 1) j, (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inr i))) *
    ∏ p ∈ Icc 1 (q n m r j), (MvPolynomial.X (Sum.inl p) + MvPolynomial.X (Sum.inr j)))

/-- the complete homogeneous polynomial `h_e(u_1, …, u_N)` -/
def hsym (e N : ℕ) : Poly := ∑ s ∈ (Icc 1 N).sym e, ((s : Multiset ℕ).map fun k => (MvPolynomial.X (Sum.inr k) : Poly)).prod

/-- **The weight `F_w = ψ_w / η_w` by Defant's formula** (arXiv:2612.35056, Prop. 3.1): in the integrand replace every monomial
`∏ ζ_j^{e_j}` by `∏ h_{e_j - b_j}(u_1, …, u_{b_j + 1})`. -/
def Fw (n m : ℕ) (r : ℕ → ℕ) : Poly := ∑ μ ∈ (integrand n m r).support, MvPolynomial.C ((integrand n m r).coeff μ) *
  ((∏ p ∈ Icc 1 (n - 1), MvPolynomial.X (Sum.inl p) ^ μ (Sum.inl p)) *
    ∏ j ∈ Icc 1 m, if b n r j ≤ μ (Sum.inr j) then hsym (μ (Sum.inr j) - b n r j) (b n r j + 1) else 0)

/-- `P` has the monomial `μ₀` with coefficient 1, and all other monomials have a smaller weight -/
def Lead (w : ℕ ⊕ ℕ → ℕ) (μ₀ : (ℕ ⊕ ℕ) →₀ ℕ) (P : MvPolynomial (ℕ ⊕ ℕ) ℤ) : Prop :=
  P.coeff μ₀ = 1 ∧ ∀ μ, P.coeff μ ≠ 0 → μ = μ₀ ∨ Finsupp.linearCombination ℕ w μ < Finsupp.linearCombination ℕ w μ₀

lemma Lead.one (w) : Lead w 0 1 := by
  refine ⟨by simp, fun μ h => Or.inl ?_⟩
  by_contra hne
  rw [coeff_one_old, if_neg (Ne.symm hne)] at h; exact h rfl

lemma Lead.mul {w : ℕ ⊕ ℕ → ℕ} {μ₀ μ₁ : (ℕ ⊕ ℕ) →₀ ℕ} {P Q : MvPolynomial (ℕ ⊕ ℕ) ℤ} (hP : Lead w μ₀ P) (hQ : Lead w μ₁ Q) :
    Lead w (μ₀ + μ₁) (P * Q) := by
  classical
  have hadd : ∀ a b : (ℕ ⊕ ℕ) →₀ ℕ, Finsupp.linearCombination ℕ w (a + b) = Finsupp.linearCombination ℕ w a + Finsupp.linearCombination ℕ w b :=
    fun a b => map_add _ a b
  constructor
  · rw [MvPolynomial.coeff_mul, sum_eq_single (μ₀, μ₁)]
    · rw [hP.1, hQ.1, one_mul]
    · intro x hx hne
      obtain ⟨a, b⟩ := x
      have hab : a + b = μ₀ + μ₁ := mem_antidiagonal.1 hx
      by_contra h
      have h1 := hP.2 a (left_ne_zero_of_mul h)
      have h2 := hQ.2 b (right_ne_zero_of_mul h)
      have h3 : Finsupp.linearCombination ℕ w a + Finsupp.linearCombination ℕ w b =
          Finsupp.linearCombination ℕ w μ₀ + Finsupp.linearCombination ℕ w μ₁ := by rw [← hadd, hab, hadd]
      rcases h1 with h1 | h1
      · have h4 : b = μ₁ := by rw [h1] at hab; exact add_left_cancel hab
        exact hne (by rw [h1, h4])
      · rcases h2 with h2 | h2
        · rw [h2] at h3; omega
        · omega
    · intro h; exact (h (by rw [HasAntidiagonal.mem_antidiagonal])).elim
  · intro μ h
    rw [MvPolynomial.coeff_mul] at h
    obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a, b⟩ := x
    have hab : a + b = μ := mem_antidiagonal.1 hx
    have h1 := hP.2 a (left_ne_zero_of_mul hne)
    have h2 := hQ.2 b (right_ne_zero_of_mul hne)
    rw [← hab, hadd, hadd]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1]; omega
    · right; rw [h2]; omega
    · right; omega

lemma Lead.prod {w} {ι : Type*} (s : Finset ι) (μ₀ : ι → (ℕ ⊕ ℕ) →₀ ℕ) (P : ι → MvPolynomial (ℕ ⊕ ℕ) ℤ) (h : ∀ i ∈ s, Lead w (μ₀ i) (P i)) :
    Lead w (∑ i ∈ s, μ₀ i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lead.one w
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Lead.lin {w : ℕ ⊕ ℕ → ℕ} {v v' : ℕ ⊕ ℕ} (h : w v' < w v) (ε : ℤ) :
    Lead w (Finsupp.single v 1) (MvPolynomial.X v + MvPolynomial.C ε * MvPolynomial.X v') := by
  classical
  have hne : v' ≠ v := by rintro rfl; exact lt_irrefl _ h
  constructor
  · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_X_old, coeff_X_old, if_pos rfl, if_neg]
    · ring
    · intro h'; exact hne ((Finsupp.single_left_inj one_ne_zero).1 h')
  · intro μ hμ
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_X_old, coeff_X_old] at hμ
    by_cases h1 : Finsupp.single v 1 = μ
    · exact Or.inl h1.symm
    · by_cases h2 : Finsupp.single v' 1 = μ
      · right; rw [← h2, Finsupp.linearCombination_single, Finsupp.linearCombination_single]; simpa using h
      · rw [if_neg h1, if_neg h2] at hμ; simp at hμ

lemma d_le_b (D : Moves n m r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) : d n m r j ≤ b n r j := by
  by_contra hcon
  unfold d at hcon
  have : lam n m r j + 1 ≤ lam n m r j := by
    calc lam n m r j + 1 = #(Icc 1 (lam n m r j + 1)) := by rw [Nat.card_Icc]; omega
      _ ≤ _ := by
        apply card_le_card; intro x hx
        rw [mem_Icc] at hx
        rw [mem_filter, mem_Icc]
        have := b_mono D hx.1 (show x ≤ j by omega) h2
        exact ⟨⟨hx.1, by omega⟩, by omega⟩
  omega

/-- the number of moves of type at least `p` -/
def rr (m : ℕ) (r : ℕ → ℕ) (p : ℕ) : ℕ := #{j ∈ Icc 1 m | p ≤ r j}
lemma rr_iff (D : Moves n m r) {p j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) : p ≤ r j ↔ j ≤ rr m r p := by
  constructor
  · intro h
    calc j = #(Icc 1 j) := by rw [Nat.card_Icc]; omega
      _ ≤ _ := by
        apply card_le_card; intro x hx
        rw [mem_Icc] at hx
        rw [mem_filter, mem_Icc]
        exact ⟨⟨hx.1, by omega⟩, h.trans (D.anti x j hx.1 hx.2 h2)⟩
  · intro h
    have := card_mem (m := m) (fun j => p ≤ r j) (fun i j h3 h4 h5 h6 => h6.trans (D.anti i j h3 h4 h5)) (h1.trans h)
    exact this.2.trans (D.anti j _ h1 h this.1)

/-- weights which make one term the largest in every factor -/
def wt (m : ℕ) (r : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ := Sum.elim (fun p => 2 * rr m r p + 1) (fun j => 2 * j)

/-- the largest monomial of the integrand -/
def top (n m : ℕ) (r : ℕ → ℕ) : (ℕ ⊕ ℕ) →₀ ℕ :=
  ∑ j ∈ Icc 1 m, (∑ _i ∈ Ico (lam n m r j + 1) j, Finsupp.single (Sum.inr j) 1 +
    ∑ p ∈ Icc 1 (q n m r j), Finsupp.single (if p ≤ r j then Sum.inl p else Sum.inr j) 1)

lemma lead_integrand (D : Moves n m r) : Lead (wt m r) (top n m r) (integrand n m r) := by
  apply Lead.prod; intro j hj
  rw [mem_Icc] at hj
  apply Lead.mul
  · apply Lead.prod; intro i hi
    rw [mem_Ico] at hi
    have := Lead.lin (w := wt m r) (v := Sum.inr j) (v' := Sum.inr i) (by simp only [wt, Sum.elim_inr]; omega) (-1)
    simpa [sub_eq_add_neg] using this
  · apply Lead.prod; intro p hp
    have h := rr_iff D (p := p) hj.1 hj.2
    split_ifs with h1
    · have := Lead.lin (w := wt m r) (v := Sum.inl p) (v' := Sum.inr j) (by simp only [wt, Sum.elim_inr, Sum.elim_inl]; have := h.1 h1; omega) 1
      simpa using this
    · have := Lead.lin (w := wt m r) (v := Sum.inr j) (v' := Sum.inl p) (by
        simp only [wt, Sum.elim_inr, Sum.elim_inl]; have := mt h.2 h1; omega) 1
      rw [add_comm]; simpa using this

lemma top_inr (D : Moves n m r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) : top n m r (Sum.inr j) = b n r j := by
  unfold top
  rw [Finsupp.finsetSum_apply, sum_eq_single j]
  · rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    have e1 : ∀ p, (Finsupp.single (if p ≤ r j then (Sum.inl p : ℕ ⊕ ℕ) else Sum.inr j) 1 : (ℕ ⊕ ℕ) →₀ ℕ) (Sum.inr j) = if p ≤ r j then 0 else 1 := by
      intro p; split_ifs <;> simp
    simp only [Finsupp.single_eq_same, e1, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    rw [← sum_filter_not_add_sum_filter _ (fun p => p ≤ r j), sum_congr rfl (g := fun _ => 1) (fun p hp => if_neg (mem_filter.1 hp).2),
      sum_congr rfl (g := fun _ => 0) (fun p hp => if_pos (mem_filter.1 hp).2), sum_const, sum_const_zero, smul_eq_mul, mul_one, add_zero]
    have h3 : ({p ∈ Icc 1 (q n m r j) | ¬ p ≤ r j} : Finset ℕ) = Icc (r j + 1) (q n m r j) := by
      ext p; simp only [mem_filter, mem_Icc]; omega
    rw [h3, Nat.card_Icc]
    have h4 := d_le_b D h1 h2
    have h5 := D.range j h1 h2
    have h6 := lam_lt (n := n) (m := m) (r := r) h1
    unfold q b d at *; omega
  · intro i _ hi
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    have e1 : ∑ x ∈ Ico (lam n m r i + 1) i, (Finsupp.single (Sum.inr i : ℕ ⊕ ℕ) 1 : (ℕ ⊕ ℕ) →₀ ℕ) (Sum.inr j) = 0 :=
      sum_eq_zero fun _ _ => by rw [single_apply_old, if_neg (fun h => hi (Sum.inr.inj h))]
    have e2 : ∑ p ∈ Icc 1 (q n m r i), (Finsupp.single (if p ≤ r i then (Sum.inl p : ℕ ⊕ ℕ) else Sum.inr i) 1 : (ℕ ⊕ ℕ) →₀ ℕ) (Sum.inr j) = 0 :=
      sum_eq_zero fun p _ => by
        rw [single_apply_old, if_neg]
        split_ifs <;> simp [hi]
    rw [e1, e2, add_zero]
  · intro h; exact absurd (mem_Icc.2 ⟨h1, h2⟩) h

lemma top_zero : ∀ v, top n m r v ≠ 0 → (∃ j, 1 ≤ j ∧ j ≤ m ∧ v = Sum.inr j) ∨ ∃ p, 1 ≤ p ∧ p ≤ n - 1 ∧ v = Sum.inl p := by
  intro v hv
  unfold top at hv
  rw [Finsupp.finsetSum_apply] at hv
  obtain ⟨j, hj, h⟩ := exists_ne_zero_of_sum_ne_zero hv
  rw [mem_Icc] at hj
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at h
  by_cases h1 : ∑ i ∈ Ico (lam n m r j + 1) j, (Finsupp.single (Sum.inr j : ℕ ⊕ ℕ) 1 : (ℕ ⊕ ℕ) →₀ ℕ) v = 0
  · rw [h1, zero_add] at h
    obtain ⟨p, hp, h2⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [mem_Icc] at hp
    have h3 : (if p ≤ r j then (Sum.inl p : ℕ ⊕ ℕ) else Sum.inr j) = v := by
      by_contra hne; exact h2 (by rw [single_apply_old, if_neg hne])
    split_ifs at h3
    · right; exact ⟨p, hp.1, by have := hp.2; unfold q at this; omega, h3.symm⟩
    · left; exact ⟨j, hj.1, hj.2, h3.symm⟩
  · obtain ⟨i, _, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    left; refine ⟨j, hj.1, hj.2, ?_⟩
    by_contra hne; exact h2 (by rw [single_apply_old, if_neg (Ne.symm hne)])

/-- setting `u = 0` -/
def ev0 : Poly →+* Poly := (MvPolynomial.aeval (Sum.elim (fun p => MvPolynomial.X (Sum.inl p)) (fun _ => 0)) : Poly →ₐ[ℤ] Poly).toRingHom
lemma ev0_C (a : ℤ) : ev0 (MvPolynomial.C a) = MvPolynomial.C a := by simp [ev0]
lemma ev0_x (p : ℕ) : ev0 (MvPolynomial.X (Sum.inl p)) = MvPolynomial.X (Sum.inl p) := by simp [ev0]
lemma ev0_u (k : ℕ) : ev0 (MvPolynomial.X (Sum.inr k)) = 0 := by simp [ev0]
lemma ev0_hsym (e N : ℕ) : ev0 (hsym e N) = if e = 0 then 1 else 0 := by
  unfold hsym
  rw [map_sum]
  cases e with
  | zero =>
    rw [if_pos rfl, Finset.sym_zero, sum_singleton]
    have : ((∅ : Sym ℕ 0) : Multiset ℕ) = 0 := rfl
    rw [this]; simp
  | succ e =>
    rw [if_neg (by omega)]
    apply sum_eq_zero; intro s _
    rw [map_multiset_prod, Multiset.map_map]
    obtain ⟨a, ha⟩ := s.exists_mem
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    exact ⟨a, ha, ev0_u a⟩

/-- the `x`-part of a monomial -/
def xpart (n : ℕ) (μ : (ℕ ⊕ ℕ) →₀ ℕ) : (ℕ ⊕ ℕ) →₀ ℕ := ∑ p ∈ Icc 1 (n - 1), Finsupp.single (Sum.inl p) (μ (Sum.inl p))
lemma xpart_apply (μ : (ℕ ⊕ ℕ) →₀ ℕ) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n - 1) : xpart n μ (Sum.inl p) = μ (Sum.inl p) := by
  unfold xpart
  rw [Finsupp.finsetSum_apply, sum_eq_single p]
  · simp
  · intro i _ hi; rw [single_apply_old, if_neg (fun h => hi (Sum.inl.inj h))]
  · intro h; exact absurd (mem_Icc.2 ⟨h1, h2⟩) h

/-- **The coefficient of `∏_j ∏_{p ≤ r_j} x_p` in `F_w` is 1.** -/
theorem coeff_Fw (D : Moves n m r) : (ev0 (Fw n m r)).coeff (xpart n (top n m r)) = 1 := by
  classical
  have hL := lead_integrand D
  have hterm : ∀ μ : (ℕ ⊕ ℕ) →₀ ℕ, (ev0 (MvPolynomial.C ((integrand n m r).coeff μ) *
      ((∏ p ∈ Icc 1 (n - 1), MvPolynomial.X (Sum.inl p) ^ μ (Sum.inl p)) *
      ∏ j ∈ Icc 1 m, if b n r j ≤ μ (Sum.inr j) then hsym (μ (Sum.inr j) - b n r j) (b n r j + 1) else 0))).coeff (xpart n (top n m r)) =
      if (∀ j ∈ Icc 1 m, μ (Sum.inr j) = b n r j) ∧ xpart n μ = xpart n (top n m r) then (integrand n m r).coeff μ else 0 := by
    intro μ
    rw [map_mul, map_mul, ev0_C, map_prod, map_prod]
    have h1 : ∏ p ∈ Icc 1 (n - 1), ev0 (MvPolynomial.X (Sum.inl p) ^ μ (Sum.inl p)) = MvPolynomial.monomial (xpart n μ) 1 := by
      unfold xpart
      rw [MvPolynomial.monomial_sum_one]
      apply prod_congr rfl; intro p _
      rw [map_pow, ev0_x, MvPolynomial.X_pow_eq_monomial]
    have h2 : ∏ j ∈ Icc 1 m, ev0 (if b n r j ≤ μ (Sum.inr j) then hsym (μ (Sum.inr j) - b n r j) (b n r j + 1) else 0) =
        if ∀ j ∈ Icc 1 m, μ (Sum.inr j) = b n r j then 1 else 0 := by
      split_ifs with h
      · apply prod_eq_one; intro j hj
        rw [if_pos (h j hj).ge, ev0_hsym, if_pos (by rw [h j hj]; omega)]
      · push_neg at h
        obtain ⟨j, hj, hne⟩ := h
        apply prod_eq_zero hj
        split_ifs with h3
        · rw [ev0_hsym, if_neg (by omega)]
        · exact map_zero _
    rw [h1, h2]
    by_cases ha : ∀ j ∈ Icc 1 m, μ (Sum.inr j) = b n r j
    · rw [if_pos ha, mul_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hb : xpart n μ = xpart n (top n m r)
      · rw [if_pos hb.symm, if_pos ⟨ha, hb⟩, mul_one]
      · rw [if_neg (Ne.symm hb), if_neg (fun h => hb h.2), mul_zero]
    · rw [if_neg ha, if_neg (fun h => ha h.1), mul_zero, mul_zero]
      simp
  unfold Fw
  rw [map_sum, MvPolynomial.coeff_sum, sum_congr rfl (fun μ _ => hterm μ), sum_eq_single (top n m r)]
  · rw [if_pos ⟨fun j hj => by rw [mem_Icc] at hj; exact top_inr D hj.1 hj.2, rfl⟩]; exact hL.1
  · intro μ hμ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hle : top n m r ≤ μ := by
      intro v
      by_cases hv : top n m r v = 0
      · rw [hv]; exact Nat.zero_le _
      · rcases top_zero v hv with ⟨j, h3, h4, rfl⟩ | ⟨p, h3, h4, rfl⟩
        · rw [top_inr D h3 h4, h1 j (mem_Icc.2 ⟨h3, h4⟩)]
        · rw [← xpart_apply μ h3 h4, h2, xpart_apply _ h3 h4]
    obtain ⟨ν, rfl⟩ := exists_add_of_le hle
    rcases hL.2 _ (MvPolynomial.mem_support_iff.1 hμ) with h | h
    · exact hne h
    · rw [map_add] at h; omega
  · intro h
    exfalso; apply h; rw [MvPolynomial.mem_support_iff, hL.1]; exact one_ne_zero

/-- **The projection formula for the tower of projective bundles**, used as a hypothesis: the push-forward of the Euler class of
`⊕_p Hom(W_{J_p}, ℂ_{x_p})` on the tower `Y` is `F_w`, and it is a positive multiple `δ` of the class of the image `M_w`.
(Fulton, Intersection theory, Ch. 1, 3; Defant, arXiv:2612.35056, Lemma 4.2, for the integral over `Y`.) -/
structure ProjectionFormula (μ : MultidegreeTheory) : Prop where
  push : ∀ n m r, Moves n m r → ∃ δ : ℕ, 1 ≤ δ ∧ (δ : Poly) * μ.cls (Aw n m r) (MwBar n m r) = Fw n m r

/-- **Theorem 2**: the class of `M_w` is `F_w`. -/
theorem class_eq (μ : MultidegreeTheory) (hμ : ProjectionFormula μ) (D : Moves n m r) : μ.cls (Aw n m r) (MwBar n m r) = Fw n m r := by
  obtain ⟨δ, h1, h2⟩ := hμ.push n m r D
  have h3 := coeff_Fw D
  rw [← h2, map_mul, map_natCast, ← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C_mul] at h3
  have h4 : (δ : ℤ) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h
    · exact h
    · omega
  have h5 : δ = 1 := by exact_mod_cast h4
  rw [← h2, h5, Nat.cast_one, one_mul]

/-- **Double Schubert positivity (Problem 11.3)**, relative to the standard facts in `MultidegreeTheory` and `ProjectionFormula`:
for every state, the weight `F_w` is a sum with positive integer coefficients of products of jump rates and double Schubert
polynomials. -/
theorem double_schubert_positivity (μ : MultidegreeTheory) (hμ : ProjectionFormula μ) (D : Moves n m r) : PosForm n (Fw n m r) := by
  rw [← class_eq μ hμ D]
  exact pos_of_stable μ n _ _ rfl (Aw_good D) (Aw_box D) (Aw_rates D) _ (MwBar_var D) (MwBar_stable D)

/-- The same for `ψ_w = η_w F_w`, where `η_w` is a product of jump rates. -/
theorem weight_positivity (μ : MultidegreeTheory) (hμ : ProjectionFormula μ) (D : Moves n m r) (η : List (ℕ × ℕ))
    (hη : ∀ a ∈ η, 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 + a.2 ≤ n) : PosForm n ((η.map rate).prod * Fw n m r) := by
  induction η with
  | nil => simpa using double_schubert_positivity μ hμ D
  | cons a η ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (ih fun x hx => hη x (List.mem_cons_of_mem _ hx)).rate_mul a (hη a List.mem_cons_self)

end TasepCut

#print axioms TasepCut.MwBar_var
#print axioms TasepCut.coeff_Fw
#print axioms TasepCut.double_schubert_positivity
#print axioms TasepCut.weight_positivity
