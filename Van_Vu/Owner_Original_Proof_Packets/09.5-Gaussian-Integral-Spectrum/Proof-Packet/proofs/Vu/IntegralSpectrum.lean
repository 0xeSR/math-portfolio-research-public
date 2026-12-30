import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Vu 9.5: a sign-matrix counterexample family
This module checks the algebraic construction, not historical priority.
-/

open Matrix Polynomial
namespace Vu.IntegralSpectrum

variable {m : ℕ}
local notation "Mat" => Matrix (Fin m) (Fin m) ℤ
local notation "BigMat" => Matrix (Sum (Fin m) (Fin m)) (Sum (Fin m) (Fin m)) ℤ

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

theorem sign_inj : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> simp [sign] at h ⊢

/-- Free signs: one for every entry, and a second off the diagonal. -/
def Off (m : ℕ) := {ij : Fin m × Fin m // ij.1 ≠ ij.2}

def second (b : Off m → Bool) (a : Fin m → Fin m → Bool) (i j : Fin m) : ℤ :=
  if h : i = j then -sign (a i j) else sign (b ⟨(i,j),h⟩)

def A (a : Fin m → Fin m → Bool) : Mat := fun i j => sign (a i j)
def B (a : Fin m → Fin m → Bool) (b : Off m → Bool) : Mat :=
  fun i j => if i ≤ j then second b a i j else -sign (a i j)
def C (a : Fin m → Fin m → Bool) (b : Off m → Bool) : Mat :=
  fun i j => if i ≤ j then sign (a i j) else second b a i j
def D (a : Fin m → Fin m → Bool) (b : Off m → Bool) : Mat :=
  fun i j => if i ≤ j then second b a i j else -second b a i j

def signMatrix (a : Fin m → Fin m → Bool) (b : Off m → Bool) : BigMat :=
  Matrix.fromBlocks (A a) (B a b) (C a b) (D a b)

theorem row_sums_equal (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    C a b + D a b = A a + B a b := by
  ext i j
  by_cases h : i ≤ j <;> simp [A,B,C,D,h]

theorem upper_strict (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    ∀ i j, j ≤ i → (A a + B a b) i j = 0 := by
  intro i j h
  rcases lt_or_eq_of_le h with hlt | heq
  · have hh : ¬ i ≤ j := not_le.mpr hlt
    simp [A,B,hh]
  · subst j
    simp [A,B,second]

theorem lower_strict (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    ∀ i j, i ≤ j → (D a b - B a b) i j = 0 := by
  intro i j h
  simp [D,B,h]

theorem entry_signs (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    ∀ i j, (signMatrix a b) i j = 1 ∨ (signMatrix a b) i j = -1 := by
  intro i j
  have hsec (x y : Fin m) : second b a x y = 1 ∨ second b a x y = -1 := by
    unfold second
    split
    · rcases sign_cases (a x y) with h | h <;> simp [h]
    · exact sign_cases _
  cases i <;> cases j <;> simp only [signMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  · exact sign_cases _
  · rename_i i j
    by_cases h : i ≤ j
    · simpa [B,h] using hsec i j
    · rcases sign_cases (a i j) with hs | hs <;> simp [B,h,hs]
  · rename_i i j
    by_cases h : i ≤ j
    · simpa [C,h] using sign_cases (a i j)
    · simpa [C,h] using hsec i j
  · rename_i i j
    by_cases h : i ≤ j
    · simpa [D,h] using hsec i j
    · rcases hsec i j with hs | hs <;> simp [D,h,hs]

/-- The adapted basis; it sends `(u,v)` to `(u,u+v)`. -/
def P : BigMat := Matrix.fromBlocks 1 0 1 1
/-- The inverse adapted basis. -/
def Pinv : BigMat := Matrix.fromBlocks 1 0 (-1) 1

theorem PinvP : Pinv (m:=m) * P = 1 := by
  simp [P, Pinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem PPinv : P (m:=m) * Pinv = 1 := by
  simp [P, Pinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

def adapted (a : Fin m → Fin m → Bool) (b : Off m → Bool) : BigMat :=
  Matrix.fromBlocks (A a + B a b) (B a b) 0 (D a b - B a b)

theorem intertwine (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    signMatrix a b * P = P * adapted a b := by
  simp only [signMatrix,P,adapted,Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,
    Matrix.one_mul,Matrix.zero_mul,add_zero,zero_add]
  rw [row_sums_equal]
  simp

theorem strict_upper_charpoly (M : Mat) (h : ∀ i j, j ≤ i → M i j = 0) :
    M.charpoly = X ^ m := by
  have hb : M.BlockTriangular id := by
    intro i j hij
    exact h i j (le_of_lt hij)
  rw [Matrix.charpoly_of_upperTriangular M hb]
  simp [h _ _ le_rfl]

theorem transpose_charpoly (M : Mat) : (Mᵀ).charpoly = M.charpoly := by
  unfold Matrix.charpoly
  have hc : Mᵀ.charmatrix = M.charmatrixᵀ := by
    ext i j : 1
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, eq_comm]
  rw [hc, Matrix.det_transpose]

theorem strict_lower_charpoly (M : Mat) (h : ∀ i j, i ≤ j → M i j = 0) :
    M.charpoly = X ^ m := by
  rw [← transpose_charpoly M]
  exact strict_upper_charpoly Mᵀ (fun i j hij => h j i hij)

theorem adapted_charpoly (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    (adapted a b).charpoly = X ^ (2*m) := by
  rw [adapted, Matrix.charpoly_fromBlocks_zero₂₁,
    strict_upper_charpoly _ (upper_strict a b),
    strict_lower_charpoly _ (lower_strict a b), ← pow_add, two_mul]

theorem adapted_pow_zero (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    adapted a b ^ (2*m) = 0 := by
  have h := Matrix.aeval_self_charpoly (adapted a b)
  rw [adapted_charpoly a b, map_pow, aeval_X] at h
  exact h

theorem intertwine_pow (a : Fin m → Fin m → Bool) (b : Off m → Bool) (k : ℕ) :
    signMatrix a b ^ k * P = P * adapted a b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, intertwine a b, ← Matrix.mul_assoc,
      ih, Matrix.mul_assoc]

/-- Every matrix in the constructed sign family is nilpotent. -/
theorem signMatrix_pow_zero (a : Fin m → Fin m → Bool) (b : Off m → Bool) :
    signMatrix a b ^ (2*m) = 0 := by
  have h := intertwine_pow a b (2*m)
  rw [adapted_pow_zero, Matrix.mul_zero] at h
  have hh := congrArg (fun X : BigMat => X * Pinv) h
  simpa [Matrix.mul_assoc, PPinv] using hh

/-- Distinct choices of the first mask and the off-diagonal mask give distinct matrices. -/
theorem family_injective : Function.Injective
    (fun ab : (Fin m → Fin m → Bool) × (Off m → Bool) => signMatrix ab.1 ab.2) := by
  intro a b h
  have hA : A a.1 = A b.1 := by
    simpa [signMatrix] using congrArg Matrix.toBlocks₁₁ h
  have hB : B a.1 a.2 = B b.1 b.2 := by
    simpa [signMatrix] using congrArg Matrix.toBlocks₁₂ h
  have hC : C a.1 a.2 = C b.1 b.2 := by
    simpa [signMatrix] using congrArg Matrix.toBlocks₂₁ h
  apply Prod.ext
  · funext i j
    apply sign_inj
    exact congrFun (congrFun hA i) j
  · funext ij
    rcases ij with ⟨⟨i,j⟩,hne⟩
    apply sign_inj
    by_cases hle : i ≤ j
    · have hh := congrFun (congrFun hB i) j
      simpa [B,second,hle,hne] using hh
    · have hh := congrFun (congrFun hC i) j
      simpa [C,second,hle,hne] using hh

instance offFintype (m : ℕ) : Fintype (Off m) := by
  unfold Off
  infer_instance

def diagEquiv (m : ℕ) : {ij : Fin m × Fin m // ij.1 = ij.2} ≃ Fin m where
  toFun x := x.1.1
  invFun i := ⟨(i,i), rfl⟩
  left_inv := by rintro ⟨⟨i,j⟩,h⟩; cases h; rfl
  right_inv := fun _ => rfl

theorem off_card (m : ℕ) : Fintype.card (Off m) = m*m - m := by
  unfold Off
  rw [Fintype.card_subtype_compl (fun ij : Fin m × Fin m => ij.1 = ij.2)]
  rw [Fintype.card_congr (diagEquiv m)]
  simp

noncomputable def family (m : ℕ) : Finset (Matrix (Sum (Fin m) (Fin m)) (Sum (Fin m) (Fin m)) ℤ) := by
  classical
  exact Finset.univ.image (fun ab : (Fin m → Fin m → Bool) × (Off m → Bool) => signMatrix ab.1 ab.2)

theorem family_card (m : ℕ) : (family m).card = 2^(m*m + (m*m - m)) := by
  classical
  unfold family
  rw [Finset.card_image_of_injective _ family_injective]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, off_card, ← pow_mul, ← pow_add]

theorem every_member (m : ℕ) (M : Matrix (Sum (Fin m) (Fin m)) (Sum (Fin m) (Fin m)) ℤ) (h : M ∈ family m) :
    (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M^(2*m) = 0 := by
  classical
  rw [family, Finset.mem_image] at h
  obtain ⟨⟨a,b⟩,_,rfl⟩ := h
  exact ⟨entry_signs a b, signMatrix_pow_zero a b⟩

abbrev Index (m : ℕ) := Sum (Fin m) (Fin m)

def signsOfMask (m : ℕ) (f : Index m → Index m → Bool) :
    Matrix (Index m) (Index m) ℤ := fun i j => sign (f i j)

theorem mask_injective (m : ℕ) : Function.Injective (signsOfMask m) := by
  intro f g h
  funext i j
  apply sign_inj
  exact congrFun (congrFun h i) j

noncomputable def allSignMatrices (m : ℕ) : Finset (Matrix (Index m) (Index m) ℤ) := by
  classical
  exact Finset.univ.image (signsOfMask m)

theorem all_sign_card (m : ℕ) : (allSignMatrices m).card = 2^((m+m)*(m+m)) := by
  classical
  unfold allSignMatrices
  rw [Finset.card_image_of_injective _ (mask_injective m)]
  simp [Fintype.card_fun, ← pow_mul, Index]

theorem signed_mem_all (m : ℕ) (M : Matrix (Index m) (Index m) ℤ)
    (h : ∀ i j, M i j = 1 ∨ M i j = -1) : M ∈ allSignMatrices m := by
  classical
  unfold allSignMatrices
  refine Finset.mem_image.mpr ⟨fun i j => decide (M i j = 1), Finset.mem_univ _, ?_⟩
  ext i j
  rcases h i j with hi | hi <;> simp [signsOfMask, sign, hi]

noncomputable def nilpotentSigns (m : ℕ) : Finset (Matrix (Index m) (Index m) ℤ) := by
  classical
  exact (allSignMatrices m).filter (fun M => M^(2*m) = 0)

theorem family_subset_nilpotentSigns (m : ℕ) : family m ⊆ nilpotentSigns m := by
  classical
  intro M h
  obtain ⟨hs,hpow⟩ := every_member m M h
  exact Finset.mem_filter.mpr ⟨signed_mem_all m M hs, hpow⟩

theorem nilpotent_sign_count_lower (m : ℕ) :
    2^(m*m + (m*m - m)) ≤ (nilpotentSigns m).card := by
  rw [← family_card]
  exact Finset.card_le_card (family_subset_nilpotentSigns m)

/-- The exact count contradicts any o(n²)-logarithmic estimate for such matrices. -/
theorem count_greater_than_quarter_square (m : ℕ) (hm : 2 ≤ m) :
    2^(m*m) < (nilpotentSigns m).card := by
  apply lt_of_lt_of_le _ (nilpotent_sign_count_lower m)
  have h : m < m*m := by nlinarith
  have h' : m*m < m*m + (m*m - m) := by omega
  exact Nat.pow_lt_pow_right (by decide) h'

/-- Every member of the family has only zero characteristic roots. -/
theorem family_charpoly (m : ℕ) (M : Matrix (Index m) (Index m) ℤ)
    (h : M ∈ family m) : M.charpoly = X^(m+m) := by
  have hz : IsNilpotent M := ⟨2*m, (every_member m M h).2⟩
  have hc := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hz).eq_zero
  simpa [Index] using sub_eq_zero.mp hc

/-- The denominator-scaled lower bound on uniform nilpotent probability. -/
theorem probability_lower_crossmultiplied (m : ℕ) :
    (allSignMatrices m).card ≤ 2^(2*m*m+m) * (nilpotentSigns m).card := by
  rw [all_sign_card]
  apply le_trans _ (Nat.mul_le_mul_left _ (nilpotent_sign_count_lower m))
  rw [← pow_add]
  have hm : m ≤ m*m := by
    cases m <;> simp
  have hsub := Nat.sub_add_cancel hm
  have h : (m+m)*(m+m) = 2*m*m+m+(m*m+(m*m-m)) := by nlinarith
  rw [h]

#print axioms family_charpoly
#print axioms probability_lower_crossmultiplied
#print axioms all_sign_card
#print axioms nilpotent_sign_count_lower
#print axioms count_greater_than_quarter_square
#print axioms family_card
#print axioms every_member
#print axioms entry_signs
#print axioms signMatrix_pow_zero
#print axioms family_injective

end Vu.IntegralSpectrum
