module

public import Vu.Resilience
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-! Vu 11.6: finite conditional-counting and limiting deduction.
The estimates of Xie and Hu--Song--Wu are external mathematical inputs.
No unproved constant or axiom is declared here. -/
namespace Vu.Stubborn
open Vu.Resilience Finset Filter
open scoped BigOperators Topology

abbrev Prefix (n : ℕ) := Fin (n+1) → Fin n → Bool
abbrev Col (n : ℕ) := Fin (n+1) → Bool

def pref {n : ℕ} (M : SignArray (n+1)) : Prefix n := fun i j => M i j.castSucc

def extend {n : ℕ} (a : Prefix n) (v : Col n) : SignArray (n+1) :=
  fun i => Fin.lastCases (v i) (a i)

theorem extend_spec {n : ℕ} (M : SignArray (n+1)) :
    extend (pref M) (fun i => M i (Fin.last n)) = M := by
  funext i j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [extend, pref]

noncomputable def nilDet (n : ℕ) : Finset (SignArray n) := by
  classical
  exact univ.filter (fun M =>
    Matrix.det (fun i j => if M i j then (1:ℤ) else -1) = 0)

noncomputable def rowPoss (n : ℕ) : Finset (SignArray n) := by
  classical
  exact univ.filter (fun M => ∃ i j : Fin n, i ≠ j ∧ ∃ b : Bool, PossibleRowTwins M i j b)

noncomputable def pairStable (n : ℕ) : Finset (SignArray n) := by
  classical
  exact rowPoss n ∪ (rowPoss n).image Matrix.transpose

theorem mem_pairStable {n : ℕ} (M : SignArray n) :
    M ∈ pairStable n ↔ M ∈ rowPoss n ∨ M.transpose ∈ rowPoss n := by
  classical
  simp only [pairStable, mem_union, mem_image]
  constructor
  · rintro (hr | ⟨N,hN,rfl⟩)
    · exact Or.inl hr
    · exact Or.inr (by simpa using hN)
  · rintro (hr|hc)
    · exact Or.inl hr
    · exact Or.inr ⟨_,hc,Matrix.transpose_transpose M⟩

theorem rowPoss_completion {n : ℕ} {M N : SignArray n} (h : IsCompletion M N)
    (hm : M ∈ rowPoss n) : N ∈ rowPoss n := by
  classical
  simp only [rowPoss, mem_filter, mem_univ, true_and] at hm ⊢
  obtain ⟨i,j,hij,b,hb⟩ := hm
  exact ⟨i,j,hij,b,(possibleRowTwins_completion_iff h i j b).mp hb⟩

theorem stable_switch {n : ℕ} (S : Finset (Fin n)) (M : SignArray n)
    (hM : M ∈ pairStable n) : switchDiag S M ∈ pairStable n := by
  rw [mem_pairStable] at hM ⊢
  have hc := switchDiag_completion M S
  rcases hM with h|h
  · exact Or.inl (rowPoss_completion hc h)
  · exact Or.inr (rowPoss_completion (fun i j hne => hc j i hne.symm) h)

theorem rowPoss_card (n : ℕ) : (rowPoss n).card ≤ (n*n*2)*(2^(n*(n-1))*4) := by
  classical
  let P := Fin n × Fin n × Bool
  let F : P → Finset (SignArray n) := fun t => if t.1 = t.2.1 then ∅ else
    univ.filter (fun M => PossibleRowTwins M t.1 t.2.1 t.2.2)
  have hF (t : P) : (F t).card ≤ 2^(n*(n-1))*4 := by
    by_cases ht : t.1 = t.2.1
    · simp [F,ht]
    · have h := card_possibleRowTwins t.1 t.2.1 ht t.2.2
      simpa [F,ht,Nat.card_eq_fintype_card,Fintype.card_subtype] using h.le
  have hs : rowPoss n ⊆ univ.biUnion F := by
    intro M hm
    simp only [rowPoss,mem_filter,mem_univ,true_and] at hm
    obtain ⟨i,j,hij,b,hb⟩ := hm
    exact mem_biUnion.mpr ⟨(i,j,b),mem_univ _,by simpa [F,hij] using hb⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ t : P, (F t).card := card_biUnion_le
    _ ≤ ∑ _t : P, 2^(n*(n-1))*4 := sum_le_sum (fun t _ => hF t)
    _ = _ := by simp [P,mul_assoc]

theorem pairStable_card (n : ℕ) :
    (pairStable n).card ≤ 2*((n*n*2)*(2^(n*(n-1))*4)) := by
  classical
  exact (card_union_le _ _).trans
    ((Nat.add_le_add (rowPoss_card n) (card_image_le.trans (rowPoss_card n))).trans (by omega))

noncomputable def fullfiber {n : ℕ} (a : Prefix n) : Finset (SignArray (n+1)) := by
  classical
  exact (univ : Finset (Col n)).image (extend a)

theorem fullfiber_card {n : ℕ} (a : Prefix n) : (fullfiber a).card ≤ 2^(n+1) := by
  classical
  exact (card_image_le : (fullfiber a).card ≤ (univ : Finset (Col n)).card).trans (by simp [Col])

theorem mem_fullfiber {n : ℕ} (M : SignArray (n+1)) : M ∈ fullfiber (pref M) := by
  classical
  exact mem_image.mpr ⟨_,mem_univ _,extend_spec M⟩

/-- The predicates describe the four cases on a fixed matrix; in the last case its
prefix has an extra cube point. HSW's pointwise atom estimate bounds the fiber by L
cube points (an exact count); it is not replaced by an unconditional bound. -/
theorem residual_count {n : ℕ} (res comp : Finset (SignArray (n+1)))
    (rect large spanB : Finset (Prefix n)) (L : ℕ)
    (cover : ∀ M ∈ res, M ∉ comp → pref M ∉ rect → pref M ∉ large → pref M ∈ spanB)
    (pointwise : ∀ a ∈ spanB, a ∉ rect → a ∉ large →
      (res.filter (fun M => M ∉ comp ∧ pref M = a)).card ≤ L) :
    res.card ≤ comp.card + (rect.card + large.card) * 2^(n+1) + spanB.card * L := by
  classical
  let R := (rect ∪ large).biUnion fullfiber
  let G := spanB \ (rect ∪ large)
  let F : Prefix n → Finset (SignArray (n+1)) :=
    fun a => res.filter (fun M => M ∉ comp ∧ pref M = a)
  have hR : R.card ≤ (rect.card + large.card)*2^(n+1) := by
    calc
      _ ≤ ∑ a ∈ rect ∪ large, (fullfiber a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ rect ∪ large, 2^(n+1) := sum_le_sum (fun a _ => fullfiber_card a)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^(n+1)) (card_union_le rect large)
  have hG : (G.biUnion F).card ≤ spanB.card * L := by
    calc
      _ ≤ ∑ a ∈ G, (F a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ G, L := by
        apply sum_le_sum
        intro a ha
        rcases mem_sdiff.mp ha with ⟨hS,hn⟩
        exact pointwise a hS (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right L (card_le_card (sdiff_subset : G ⊆ spanB))
  have hsub : res ⊆ (comp ∪ R) ∪ G.biUnion F := by
    intro M hM
    by_cases hc : M ∈ comp
    · exact mem_union_left _ (mem_union_left _ hc)
    by_cases hr : pref M ∈ rect ∪ large
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_,hr,mem_fullfiber M⟩))
    have hB := cover M hM hc (fun h => hr (mem_union_left _ h)) (fun h => hr (mem_union_right _ h))
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hB,hr⟩,mem_filter.mpr ⟨hM,hc,rfl⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hR _)) hG))

/-- Complete finite reduction for the actual singular sign matrices, not generic bad
events. The quantitative prefix-size estimates of the external papers may be
inserted into this explicit inequality without any independence assumption. -/
theorem all_masks_bound {n : ℕ} (comp : Finset (SignArray (n+1)))
    (rect large spanB : Finset (Prefix n)) (L : ℕ)
    (cover : ∀ M ∈ nilDet (n+1) \ pairStable (n+1),
      M ∉ comp → pref M ∉ rect → pref M ∉ large → pref M ∈ spanB)
    (pointwise : ∀ a ∈ spanB, a ∉ rect → a ∉ large →
      ((nilDet (n+1) \ pairStable (n+1)).filter (fun M => M ∉ comp ∧ pref M = a)).card ≤ L) :
    (reachable univ (nilDet (n+1))).card ≤
      (pairStable (n+1)).card + 2^(n+1)*
      (comp.card + (rect.card+large.card)*2^(n+1) + spanB.card*L) := by
  classical
  have h := card_reachable_le_stable (univ : Finset (Fin (n+1)))
    (nilDet _) (pairStable _) (nilDet _ \ pairStable _)
    (fun M hm => by by_cases h : M ∈ pairStable (n+1)
                    · exact Or.inl h
                    · exact Or.inr (mem_sdiff.mpr ⟨hm,h⟩))
    (fun S _ M hm => stable_switch S M hm)
  simp only [card_univ,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (residual_count _ comp rect large spanB L cover pointwise)) _)

noncomputable def colSize (n : ℕ) : ℝ := 2^(n+1)
noncomputable def prefixSize (n : ℕ) : ℝ := 2^((n+1)*n)

theorem sample_space_card (n : ℕ) :
    Fintype.card (SignArray (n+1)) = 2^((n+1)*n)*2^(n+1) := by
  change Fintype.card (Fin (n+1) → Fin (n+1) → Bool) = _
  simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add]
  <;> ring

/-- The probability of the complement of Vu's stubbornness property under the
uniform law: the denominator is exactly the number of sign arrays. -/
noncomputable def failureProbability (n : ℕ) : ℝ :=
  ((reachable univ (nilDet (n+1))).card:ℝ)/(prefixSize n*colSize n)

structure ExternalEvents (n : ℕ) where
  comp : Finset (SignArray (n+1))
  rect : Finset (Prefix n)
  large : Finset (Prefix n)
  spanB : Finset (Prefix n)
  L : ℕ
  cover : ∀ M ∈ nilDet (n+1) \ pairStable (n+1),
    M ∉ comp → pref M ∉ rect → pref M ∉ large → pref M ∈ spanB
  pointwise : ∀ a ∈ spanB, a ∉ rect → a ∉ large →
    ((nilDet (n+1) \ pairStable (n+1)).filter (fun M => M ∉ comp ∧ pref M = a)).card ≤ L

theorem conditional_probability_bound (n : ℕ) (E : ExternalEvents n) :
    failureProbability n ≤ 16*((n:ℝ)+1)^2/colSize n+
    E.comp.card/prefixSize n+(E.rect.card:ℝ)*colSize n/prefixSize n+
    (E.large.card:ℝ)*colSize n/prefixSize n+(E.spanB.card:ℝ)*E.L/prefixSize n := by
  have hnat := all_masks_bound E.comp E.rect E.large E.spanB E.L E.cover E.pointwise
  have hs : (pairStable (n+1)).card ≤ 16*(n+1)^2*2^((n+1)*n) := by
    apply (pairStable_card (n+1)).trans
    simp only [Nat.add_sub_cancel]
    apply le_of_eq
    ring
  have htotal : (reachable univ (nilDet (n+1))).card ≤
      16*(n+1)^2*2^((n+1)*n) +
        2^(n+1)*(E.comp.card+(E.rect.card+E.large.card)*2^(n+1)+E.spanB.card*E.L) :=
    hnat.trans (Nat.add_le_add_right hs _)
  have hreal : ((reachable univ (nilDet (n+1))).card : ℝ) ≤
      16*((n:ℝ)+1)^2*prefixSize n+colSize n*
      (E.comp.card+(E.rect.card+E.large.card)*colSize n+E.spanB.card*E.L) := by
    unfold prefixSize colSize
    exact_mod_cast htotal
  have hp : 0 < prefixSize n := by unfold prefixSize; positivity
  have hc : 0 < colSize n := by unfold colSize; positivity
  unfold failureProbability
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hreal (mul_pos hp hc).le
    _ = _ := by field_simp [hp.ne',hc.ne'] <;> ring

/-- The four asymptotic inputs are kept separate. The square compressible remainder
is HSW (5.1) after subtraction of elementary twins. The rectangular remainder
is Xie Theorem 7 after subtraction of duplicate columns; the large-atom remainder
is HSW before (5.6); the last limit is precisely Xie Theorem 3 multiplied by
the polynomial maximal number L of possible final columns from HSW (5.2).
No external paper has been installed as a Lean axiom. -/
theorem stubborn_whp_of_preprint_estimates (E : (n : ℕ) → ExternalEvents n)
    (hsw_comp : Tendsto (fun n => ((E n).comp.card:ℝ)/prefixSize n) atTop (𝓝 0))
    (xie_rect : Tendsto (fun n => ((E n).rect.card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    (hsw_large : Tendsto (fun n => ((E n).large.card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    (xie_span_hsw_atom : Tendsto (fun n => ((E n).spanB.card:ℝ)*(E n).L/prefixSize n)
      atTop (𝓝 0)) : Tendsto failureProbability atTop (𝓝 0) := by
  have hbase := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => 16*((n:ℝ)+1)^2/colSize n) atTop (𝓝 0) := by
    have h' := hbase.const_mul (16:ℝ)
    simpa [colSize,Function.comp_def,mul_div_assoc] using h'
  apply squeeze_zero (fun n => by unfold failureProbability colSize prefixSize; positivity)
    (fun n => conditional_probability_bound n (E n))
  simpa using ((((ht.add hsw_comp).add xie_rect).add hsw_large).add xie_span_hsw_atom)

/-- The Xie and HSW inputs to the crucial product are SEPARATE eventual estimates:
a rare prefix has probability O((n+1)^(-99)); and at most O((n+1)^2) final cube
points are possible for each admissible prefix. Their product limit is proved. -/
theorem stubborn_whp_separate_inputs (E : (n : ℕ) → ExternalEvents n)
    (hsw_comp : Tendsto (fun n => ((E n).comp.card:ℝ)/prefixSize n) atTop (𝓝 0))
    (xie_rect : Tendsto (fun n => ((E n).rect.card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    (hsw_large : Tendsto (fun n => ((E n).large.card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    {C K : ℝ} (hC : 0 ≤ C) (_hK : 0 ≤ K)
    (xie_span : ∀ᶠ n in atTop, ((E n).spanB.card:ℝ)/prefixSize n ≤ C/((n:ℝ)+1)^99)
    (hsw_atom : ∀ᶠ n in atTop, ((E n).L:ℝ) ≤ K*((n:ℝ)+1)^2) :
    Tendsto failureProbability atTop (𝓝 0) := by
  apply stubborn_whp_of_preprint_estimates E hsw_comp xie_rect hsw_large
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hinf := (tendsto_pow_atTop (α:=ℝ) (n:=97) (by decide)).comp htop
  have hz : Tendsto (fun n : ℕ => C*K/((n:ℝ)+1)^97) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x:=C*K) (f:=atTop)).div_atTop hinf
  apply squeeze_zero' _ _ hz
  · exact .of_forall (fun n => by unfold prefixSize; positivity)
  · filter_upwards [xie_span,hsw_atom] with n hx hy
    let x : ℝ := (n:ℝ)+1
    have hpos : 0 < x := by dsimp [x]; positivity
    change _ ≤ C*K/x^97
    calc
      _ = (((E n).spanB.card:ℝ)/prefixSize n)*(E n).L := by ring
      _ ≤ (C/x^99)*(K*x^2) := mul_le_mul hx hy (by positivity) (by positivity)
      _ = C*K/x^97 := by
        rw [show (99:ℕ)=97+2 by decide,pow_add]
        field_simp [hpos.ne'] <;> ring

/-- A singular square matrix with independent initial columns has its last column
in their span. This is the algebraic bridge between Xie's cube sections and the
determinant event, over the same real field as both sources. -/
theorem last_mem_span {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hd : M.det = 0) (hi : LinearIndependent ℝ (Fin.init M.col)) :
    M.col (Fin.last n) ∈ Submodule.span ℝ (Set.range (Fin.init M.col)) := by
  by_contra h
  have hin : LinearIndependent ℝ M.col := linearIndependent_fin_succ'.2 ⟨hi,h⟩
  exact (M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_cols_iff_isUnit.mp hin)).ne_zero hd

def signReal (b : Bool) : ℝ := if b then 1 else -1

def reals {n : ℕ} (M : SignArray n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => signReal (M i j)

theorem real_det_zero {n : ℕ} (M : SignArray n) (h : M ∈ nilDet n) : (reals M).det = 0 := by
  classical
  have hz : Matrix.det (fun i j => if M i j then (1:ℤ) else -1) = 0 :=
    (mem_filter.mp h).2
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => if M i j then 1 else -1
  have hmap := (Int.castRingHom ℝ).map_det A
  have hA : A.det=0 := hz
  rw [hA] at hmap
  have heq : (Int.castRingHom ℝ).mapMatrix A = reals M := by
    rw [RingHom.mapMatrix_apply]
    ext i j
    rw [Matrix.map_apply]
    cases he : M i j <;> simp [A,reals,signReal,he]
  simpa [heq] using hmap.symm

/-- A finite cube section with no extra point cannot create a non-twin singular
completion if the prefix has full column rank. -/
theorem clean_span_excludes_residual {n : ℕ} (M : SignArray (n+1))
    (hi : LinearIndependent ℝ (Fin.init (reals M).col))
    (clean : ∀ w : Fin (n+1) → ℝ, (∀ i, w i = 1 ∨ w i = -1) →
      w ∈ Submodule.span ℝ (Set.range (Fin.init (reals M).col)) →
      ∃ j : Fin n, w = (reals M).col j.castSucc ∨ w = -(reals M).col j.castSucc)
    (hm : M ∈ nilDet (n+1)) : M ∈ pairStable (n+1) := by
  classical
  let w := (reals M).col (Fin.last n)
  have hw : ∀ i, w i = 1 ∨ w i = -1 := by
    intro i
    dsimp [w,reals,signReal,Matrix.col]
    split <;> simp
  have hs := last_mem_span (reals M) (real_det_zero M hm) hi
  obtain ⟨j,h|h⟩ := clean w hw hs
  all_goals
    apply (mem_pairStable M).2
    right
    simp only [rowPoss,mem_filter,mem_univ,true_and]
  · refine ⟨Fin.last n,j.castSucc,j.castSucc_ne_last.symm,false,?_⟩
    intro k _ _
    have hk := congrFun h k
    change signReal (M k (Fin.last n)) = signReal (M k j.castSucc) at hk
    change M k (Fin.last n) = M k j.castSucc
    cases e : M k (Fin.last n) <;> cases f : M k j.castSucc <;> first | rfl | (exfalso; norm_num [e,f,signReal] at hk)
  · refine ⟨Fin.last n,j.castSucc,j.castSucc_ne_last.symm,true,?_⟩
    intro k _ _
    have hk := congrFun h k
    change signReal (M k (Fin.last n)) = -signReal (M k j.castSucc) at hk
    change M k (Fin.last n) = !(M k j.castSucc)
    cases e : M k (Fin.last n) <;> cases f : M k j.castSucc <;> first | rfl | (exfalso; norm_num [e,f,signReal] at hk)

#print axioms clean_span_excludes_residual
#print axioms stubborn_whp_separate_inputs
#print axioms stubborn_whp_of_preprint_estimates
#print axioms rowPoss_card
#print axioms all_masks_bound
end Vu.Stubborn
