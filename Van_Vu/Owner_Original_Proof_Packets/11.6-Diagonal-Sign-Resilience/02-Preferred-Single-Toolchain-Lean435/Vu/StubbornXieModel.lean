module

public import Vu.StubbornInputs

@[expose] public section

/-! Exact transpose and sign-encoding bridge to the row-indexed Boolean
formulation of the Xie source at c9a7b6d. The definitions here mirror that
source's public realSigns, SignSpanGood and pairCollision statements so the
two checked suites have a mathematically identical finite interface.
-/
namespace Vu.StubbornXieModel
open Vu.Resilience Vu.Stubborn Finset
open scoped BigOperators
open Classical
noncomputable section

def realSigns {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun j => if x j then 1 else -1

def SignSpanGood {ι : Type*} {n : ℕ} (v : ι → Fin n → Bool) : Prop :=
  LinearIndependent ℝ (realSigns ∘ v) ∧
    ∀ x : Fin n → Bool, realSigns x ∈ Submodule.span ℝ (Set.range (realSigns ∘ v)) →
      ∃ i, realSigns x = realSigns (v i) ∨ realSigns x = -realSigns (v i)

def pairCollision {n r : ℕ} (v : Fin r → Fin n → ℝ) : Prop :=
  ∃ i j, i < j ∧ (v i = v j ∨ v i = -v j)

def transposePrefix (n : ℕ) :
    Prefix n ≃ (Fin n → Fin (n+1) → Bool) where
  toFun a j i := a i j
  invFun v i j := v j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem realSigns_cube {n : ℕ} (x : Fin n → Bool) :
    ∀ i, realSigns x i=1 ∨ realSigns x i= -1 := by
  intro i; cases h : x i <;> simp [realSigns,h]

theorem cube_repr {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, w i=1 ∨ w i= -1) :
    ∃ x : Fin n → Bool, realSigns x = w := by
  refine ⟨fun i => decide (w i=1),?_⟩
  funext i
  rcases hw i with hi|hi <;> norm_num [realSigns,hi]

theorem spanGood_iff {n : ℕ} (a : Prefix n) :
    SignSpanGood (transposePrefix n a) ↔ FullPrefix a ∧ NoExtra a := by
  change (LinearIndependent ℝ (pcols a) ∧
    (∀ x : Col n, realSigns x ∈ Submodule.span ℝ (Set.range (pcols a)) →
      ∃ i, realSigns x = pcols a i ∨ realSigns x = -pcols a i)) ↔ _
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro w hw hs
    obtain ⟨x,rfl⟩ := cube_repr w hw
    exact h2 x hs
  · rintro ⟨h1,h2⟩
    exact ⟨h1,fun x => h2 (realSigns x) (realSigns_cube x)⟩

theorem signReal_inj : Function.Injective signReal := by
  intro x y h
  cases x <;> cases y <;> norm_num [signReal] at *

theorem signReal_twist (b x : Bool) :
    signReal (twist b x) = if b then -signReal x else signReal x := by
  cases b <;> cases x <;> norm_num [twist,signReal]

theorem twins_iff_pair {n : ℕ} (a : Prefix n) :
    PrefixTwins a ↔ pairCollision (pcols a) := by
  constructor
  · rintro ⟨i,j,hij,b,hb⟩
    have he : pcols a i = pcols a j ∨ pcols a i = -pcols a j := by
      cases h : b
      · left
        funext k
        change signReal (a k i) = signReal (a k j)
        rw [hb k,signReal_twist,h]
        rfl
      · right
        funext k
        change signReal (a k i) = -signReal (a k j)
        rw [hb k,signReal_twist,h]
        rfl
    rcases lt_or_gt_of_ne hij with hi|hi
    · exact ⟨i,j,hi,he⟩
    · refine ⟨j,i,hi,?_⟩
      rcases he with he|he
      · exact Or.inl he.symm
      · exact Or.inr (by rw [he,neg_neg])
  · rintro ⟨i,j,hij,he⟩
    rcases he with he|he
    · refine ⟨i,j,hij.ne,false,?_⟩
      intro k
      apply signReal_inj
      rw [signReal_twist]
      exact congrFun he k
    · refine ⟨i,j,hij.ne,true,?_⟩
      intro k
      apply signReal_inj
      rw [signReal_twist]
      exact congrFun he k

theorem spanFailure_card_eq_row (n : ℕ) :
    (spanFailure n).card =
      Nat.card {v : Fin n → Fin (n+1) → Bool // ¬ SignSpanGood v} := by
  let e := transposePrefix n
  have he : ∀ a : Prefix n, a∈spanFailure n ↔ ¬SignSpanGood (e a) := by
    intro a
    simp [spanFailure,spanGood_iff,e]
  let E : {a // a∈spanFailure n} ≃ {v : Fin n → Fin (n+1) → Bool // ¬SignSpanGood v} :=
    { toFun := fun a => ⟨e a.1,(he a.1).mp a.2⟩
      invFun := fun v => ⟨e.symm v.1,(he _).mpr (by simpa using v.2)⟩
      left_inv := fun a => Subtype.ext (e.left_inv a.1)
      right_inv := fun v => Subtype.ext (e.right_inv v.1) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr E

def rectBool (n r : ℕ) : Set (Fin r → Fin n → Bool) :=
  {v | ¬ LinearIndependent ℝ (fun i => realSigns (v i)) ∧
    ¬ pairCollision (fun i => realSigns (v i))}

theorem rectFailure_card_eq_row (n : ℕ) :
    (rectFailure n).card =
      Nat.card {v : Fin n → Fin (n+1) → Bool // v∈rectBool (n+1) n} := by
  let e := transposePrefix n
  have he : ∀ a : Prefix n, a∈rectFailure n ↔ e a∈rectBool (n+1) n := by
    intro a
    simp only [rectFailure,mem_filter,mem_univ,true_and,twins_iff_pair,FullPrefix]
    rfl
  let E : {a // a∈rectFailure n} ≃ {v : Fin n → Fin (n+1) → Bool // v∈rectBool (n+1) n} :=
    { toFun := fun a => ⟨e a.1,(he a.1).mp a.2⟩
      invFun := fun v => ⟨e.symm v.1,(he _).mpr (by simpa using v.2)⟩
      left_inv := fun a => Subtype.ext (e.left_inv a.1)
      right_inv := fun v => Subtype.ext (e.right_inv v.1) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr E

theorem prefix_count_row (n : ℕ) :
    (Fintype.card (Fin n → Fin (n+1) → Bool):ℝ)=prefixSize n := by
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    prefixSize,pow_mul]

#print axioms spanFailure_card_eq_row
#print axioms rectFailure_card_eq_row
#print axioms prefix_count_row
end
end Vu.StubbornXieModel
