module

public import Mathlib.Algebra.BigOperators.Fin
public import Vu.PortSupport
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
@[expose] public section

/-! Exact finite integer slack encoding for the sign-specific Fourier grid
route to Vu 11.6. This proves the encoder, not the conditional atom estimate. -/

namespace Vu.StubbornSlackEncoding

open Finset
open scoped BigOperators

def bitWeight {m : ℕ} (w : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if w i then 2 ^ (i : ℕ) else 0

def signWeight {m : ℕ} (w : Fin m → Bool) : ℤ :=
  ∑ i : Fin m, (if w i then 1 else -1) * (2 : ℤ) ^ (i : ℕ)

lemma bitWeight_castSucc {m : ℕ} (w : Fin (m+1) → Bool) :
    bitWeight w = bitWeight (fun i : Fin m => w i.castSucc) +
      (if w (Fin.last m) then 2 ^ m else 0) := by
  simp [bitWeight, Fin.sum_univ_castSucc]

lemma bitWeight_snoc {m : ℕ} (w : Fin m → Bool) (b : Bool) :
    bitWeight (Fin.snoc w b) = bitWeight w + (if b then 2 ^ m else 0) := by
  rw [bitWeight_castSucc]
  simp

lemma bitWeight_lt {m : ℕ} (w : Fin m → Bool) : bitWeight w < 2 ^ m := by
  induction m with
  | zero => simp [bitWeight]
  | succ m ih =>
    rw [bitWeight_castSucc, pow_succ]
    have h := ih (fun i : Fin m => w i.castSucc)
    cases hb : w (Fin.last m) <;> simp [hb] <;> omega

lemma bitWeight_injective (m : ℕ) : Function.Injective (@bitWeight m) := by
  induction m with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    intro a b hab
    rw [bitWeight_castSucc, bitWeight_castSucc] at hab
    have ha := bitWeight_lt (fun i : Fin m => a i.castSucc)
    have hb := bitWeight_lt (fun i : Fin m => b i.castSucc)
    have hlast : a (Fin.last m) = b (Fin.last m) := by
      cases hea : a (Fin.last m) <;> cases heb : b (Fin.last m) <;>
        simp [hea, heb] at hab ⊢ <;> omega
    rw [hlast] at hab
    have hp := ih (Nat.add_right_cancel hab)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · exact congrFun hp j

lemma bitWeight_exists {m u : ℕ} (hu : u < 2 ^ m) :
    ∃ w : Fin m → Bool, bitWeight w = u := by
  induction m generalizing u with
  | zero =>
    have hz : u = 0 := by simpa using hu
    subst u
    exact ⟨fun i => Fin.elim0 i, by simp [bitWeight]⟩
  | succ m ih =>
    rw [pow_succ] at hu
    by_cases hlow : u < 2 ^ m
    · obtain ⟨w, hw⟩ := ih hlow
      exact ⟨Fin.snoc w false, by rw [bitWeight_snoc, hw]; simp⟩
    · have hv : u - 2 ^ m < 2 ^ m := by omega
      obtain ⟨w, hw⟩ := ih hv
      refine ⟨Fin.snoc w true, ?_⟩
      rw [bitWeight_snoc, hw]
      simp
      omega

theorem bitWeight_exists_unique {m u : ℕ} (hu : u < 2 ^ m) :
    ∃! w : Fin m → Bool, bitWeight w = u := by
  obtain ⟨w, hw⟩ := bitWeight_exists hu
  exact ⟨w, hw, fun w' hw' => bitWeight_injective m (hw'.trans hw.symm)⟩

lemma signWeight_castSucc {m : ℕ} (w : Fin (m+1) → Bool) :
    signWeight w = signWeight (fun i : Fin m => w i.castSucc) +
      (if w (Fin.last m) then 1 else -1) * (2 : ℤ)^m := by
  simp [signWeight, Fin.sum_univ_castSucc]

theorem signWeight_eq (m : ℕ) (w : Fin m → Bool) :
    signWeight w = 2 * (bitWeight w : ℤ) - ((2 : ℤ)^m - 1) := by
  induction m with
  | zero => simp [signWeight, bitWeight]
  | succ m ih =>
    rw [signWeight_castSucc, bitWeight_castSucc, ih, pow_succ]
    cases hb : w (Fin.last m) <;> simp [hb, Nat.cast_add, Nat.cast_pow] <;> ring

/-- For m+1 slack bits, the exact integer residual z is encodable when
    -2^m ≤ z < 2^m. The odd code 2z+1 is the signed binary sum. -/
theorem odd_slack_exists_unique (m : ℕ) (z : ℤ)
    (hl : -(2 : ℤ)^m ≤ z) (hh : z < (2 : ℤ)^m) :
    ∃! w : Fin (m+1) → Bool, signWeight w = 2*z + 1 := by
  let u : ℕ := (z+(2 : ℤ)^m).toNat
  have hzu : (u : ℤ) = z+(2 : ℤ)^m := by
    dsimp [u]
    rw [Int.toNat_of_nonneg]
    omega
  have hu : u < 2 ^ (m+1) := by
    rw [pow_succ]
    exact_mod_cast (show (u:ℤ) < (2:ℤ)^m * 2 by omega)
  obtain ⟨w, hw⟩ := bitWeight_exists hu
  have hsw : signWeight w = 2*z+1 := by
    rw [signWeight_eq, hw, hzu, pow_succ]
    ring
  refine ⟨w, hsw, ?_⟩
  intro w' hw'
  apply bitWeight_injective (m+1)
  have hrel : (bitWeight w' : ℤ) = (bitWeight w : ℤ) := by
    rw [signWeight_eq] at hw' hsw
    omega
  exact_mod_cast hrel

#print axioms bitWeight_lt
#print axioms bitWeight_exists_unique
#print axioms signWeight_eq
#print axioms odd_slack_exists_unique


noncomputable section
open Classical

def signZ (b : Bool) : ℤ := if b then 1 else -1

def signR (b : Bool) : ℝ := (signZ b : ℝ)

def residual {k : ℕ} (t : Fin k → ℤ) (b : Fin k → Bool) : ℤ :=
  ∑ i, t i * signZ (b i)

abbrev GraphIndex (k m : ℕ) := Sum (Fin k) (Option (Fin (m+1)))

def graphVec {k m : ℕ} (b : Fin k → Bool) (c : Fin (m+1) → Bool) :
    GraphIndex k m → ℝ
  | Sum.inl i => signR (b i)
  | Sum.inr none => 1
  | Sum.inr (some i) => signR (c i)

def normalCoeff' {k m : ℕ} (t : Fin k → ℤ) : GraphIndex k m → ℝ
  | Sum.inl i => 2 * (t i : ℝ)
  | Sum.inr none => 1
  | Sum.inr (some i) => -((2 : ℝ) ^ (i : ℕ))

def encodedNormal {k m : ℕ} (t : Fin k → ℤ) :
    (GraphIndex k m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, normalCoeff' t i * x i
  map_add' x y := by
    simp [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    ring

def inputProjection {k m : ℕ} :
    (GraphIndex k m → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x := fun i => x (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma graph_normal_zero {k m : ℕ} (t : Fin k → ℤ)
    (b : Fin k → Bool) (c : Fin (m+1) → Bool)
    (hc : signWeight c = 2 * residual t b + 1) :
    (encodedNormal (m := m) t) (graphVec b c) = 0 := by
  change (∑ i : GraphIndex k m, normalCoeff' t i * graphVec b c i) = 0
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [normalCoeff', graphVec, one_mul]
  have hr : (2 : ℝ) * (residual t b : ℝ) =
      ∑ i : Fin k, 2 * (t i : ℝ) * signR (b i) := by
    simp only [residual, Int.cast_sum, Int.cast_mul, signR, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hs : (signWeight c : ℝ) =
      ∑ i : Fin (m+1), (2 : ℝ) ^ (i : ℕ) * signR (c i) := by
    simp only [signWeight, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, signR, signZ]
    apply sum_congr rfl
    intro i _
    ring
  have hcR : (signWeight c : ℝ) = 2 * (residual t b : ℝ) + 1 := by exact_mod_cast hc
  simp_rw [neg_mul, sum_neg_distrib]
  rw [← hr, ← hs]
  linarith

/-- Counted approximate relations with |residual|≤R. -/
def relationWords {k : ℕ} (t : Fin k → ℤ) (R : ℤ) :=
  {b : Fin k → Bool // |residual t b| ≤ R}

/-- Graph codes carry the same relation and its unique signed binary slack. -/
def codedWords {k m : ℕ} (t : Fin k → ℤ) (R : ℤ) :=
  {bc : (Fin k → Bool) × (Fin (m+1) → Bool) //
    |residual t bc.1| ≤ R ∧ signWeight bc.2 = 2 * residual t bc.1 + 1}

instance {k : ℕ} (t : Fin k → ℤ) (R : ℤ) : Fintype (relationWords t R) := by
  unfold relationWords; infer_instance
instance {k m : ℕ} (t : Fin k → ℤ) (R : ℤ) : Fintype (codedWords (m := m) t R) := by
  unfold codedWords; infer_instance

lemma relation_code_unique {k : ℕ} (m : ℕ) (t : Fin k → ℤ) (R : ℤ)
    (hR : R < (2 : ℤ)^m) (b : relationWords t R) :
    ∃! c : Fin (m+1) → Bool, signWeight c = 2 * residual t b.1 + 1 := by
  have hb := abs_le.mp b.2
  apply odd_slack_exists_unique
  · omega
  · omega

noncomputable def relationCodeEquiv {k : ℕ} (m : ℕ) (t : Fin k → ℤ) (R : ℤ)
    (hR : R < (2 : ℤ)^m) : relationWords t R ≃ codedWords (m := m) t R :=
  { toFun := fun b =>
      ⟨(b.1, Classical.choose (relation_code_unique m t R hR b)),
        b.2, (Classical.choose_spec (relation_code_unique m t R hR b)).1⟩
    invFun := fun bc => ⟨bc.1.1, bc.2.1⟩
    left_inv := fun b => Subtype.ext rfl
    right_inv := fun bc => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact ((Classical.choose_spec
          (relation_code_unique m t R hR ⟨bc.1.1, bc.2.1⟩)).2 bc.1.2 bc.2.2).symm }

theorem relation_card_preserved {k : ℕ} (m : ℕ) (t : Fin k → ℤ) (R : ℤ)
    (hR : R < (2 : ℤ)^m) :
    Fintype.card (relationWords t R) = Fintype.card (codedWords (m := m) t R) :=
  Fintype.card_congr (relationCodeEquiv m t R hR)

def codedGraphSet {k m : ℕ} (t : Fin k → ℤ) (R : ℤ) :
    Set (GraphIndex k m → ℝ) :=
  Set.range (fun bc : codedWords (m := m) t R => graphVec bc.1.1 bc.1.2)

def relationSet {k : ℕ} (t : Fin k → ℤ) (R : ℤ) : Set (Fin k → ℝ) :=
  Set.range (fun b : relationWords t R => fun i => signR (b.1 i))

theorem slack_span_annihilated {k m : ℕ} (t : Fin k → ℤ) (R : ℤ) :
    Submodule.span ℝ (codedGraphSet (m := m) t R) ≤ LinearMap.ker (encodedNormal t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨bc,rfl⟩
  exact graph_normal_zero t bc.1.1 bc.1.2 bc.2.2

theorem projection_graph_set {k m : ℕ} (t : Fin k → ℤ) (R : ℤ)
    (hR : R < (2 : ℤ)^m) :
    inputProjection '' codedGraphSet (m := m) t R = relationSet t R := by
  ext x
  constructor
  · rintro ⟨_,⟨bc,rfl⟩,rfl⟩
    exact ⟨⟨bc.1.1,bc.2.1⟩,rfl⟩
  · rintro ⟨b,rfl⟩
    let bc := relationCodeEquiv m t R hR b
    exact ⟨graphVec bc.1.1 bc.1.2,⟨bc,rfl⟩,rfl⟩

theorem projection_span {k m : ℕ} (t : Fin k → ℤ) (R : ℤ)
    (hR : R < (2 : ℤ)^m) :
    Submodule.map inputProjection (Submodule.span ℝ (codedGraphSet (m := m) t R)) =
    Submodule.span ℝ (relationSet t R) := by
  rw [Submodule.map_span, projection_graph_set t R hR]

#print axioms graph_normal_zero
#print axioms relation_card_preserved
#print axioms slack_span_annihilated
#print axioms projection_span

end
end Vu.StubbornSlackEncoding
