import Vu.IntegralSpectrum

/-!
# Vu 9.5: sign matrices with integral spectrum in every order
The count is for an explicitly parametrized finite family, and its roots are
integers. This proves a stronger counterexample bound, not a priority claim.
-/
namespace Vu.IntegralSpectrumAllOrders
open Matrix Polynomial
open Vu.IntegralSpectrum (sign sign_cases sign_inj)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem charpoly_of_intertwine (M T P Q : Matrix I I ℤ)
    (hP : P * Q = 1) (hMT : M * P = P * T) : M.charpoly = T.charpoly := by
  let f := (C : ℤ →+* ℤ[X]).mapMatrix (m := I)
  have hp : f P * f Q = 1 := by rw [← map_mul, hP, map_one]
  have hdet : (f P).det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hp
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  have hmap : f M * f P = f P * f T := by rw [← map_mul, ← map_mul, hMT]
  have hs := (Matrix.scalar_commute (X : ℤ[X]) (fun a => Commute.all _ _) (f P)).eq
  have hc : M.charmatrix * f P = f P * T.charmatrix := by
    change ((Matrix.scalar I) X - f M) * f P = f P * ((Matrix.scalar I) X - f T)
    rw [sub_mul, mul_sub, hs, hmap]
  have h := congrArg Matrix.det hc
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (f P).det] at h
  exact mul_right_cancel₀ hdet h

section even
variable {m : ℕ}
abbrev PairIndex (m : ℕ) := Sum (Fin m) (Fin m)
abbrev Mask (m : ℕ) := Fin m → Fin m → Bool
local notation "Mat" => Matrix (Fin m) (Fin m) ℤ
local notation "BigMat" => Matrix (PairIndex m) (PairIndex m) ℤ

def A (a : Mask m) : Mat := fun i j => sign (a i j)
def B (a b : Mask m) : Mat :=
  fun i j => if i ≤ j then sign (b i j) else -sign (a i j)
def Cblk (a b : Mask m) : Mat :=
  fun i j => if i ≤ j then sign (a i j) else sign (b i j)
def D (_a b : Mask m) : Mat :=
  fun i j => if i ≤ j then sign (b i j) else -sign (b i j)

def M (a b : Mask m) : BigMat := fromBlocks (A a) (B a b) (Cblk a b) (D a b)
def U (a b : Mask m) : Mat := A a + B a b
def L (a b : Mask m) : Mat := D a b - B a b

theorem U_upper (a b : Mask m) : (U a b).BlockTriangular id := by
  intro i j h
  have hle : ¬ i ≤ j := by simpa using not_le.mpr h
  simp [U,A,B,hle]
theorem L_strictLower (a b : Mask m) : ∀ i j, i ≤ j → L a b i j = 0 := by
  intro i j h
  simp [L,D,B,h]
theorem row_sums_equal (a b : Mask m) : Cblk a b + D a b = U a b := by
  ext i j
  by_cases h : i ≤ j <;> simp [U,A,B,Cblk,D,h]
theorem entry_signs (a b : Mask m) : ∀ i j, M a b i j = 1 ∨ M a b i j = -1 := by
  intro i j
  cases i <;> cases j <;> simp only [M,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  · exact sign_cases _
  · rename_i i j
    by_cases h : i ≤ j
    · simpa [B,h] using sign_cases (b i j)
    · rcases sign_cases (a i j) with hs | hs <;> simp [B,h,hs]
  · rename_i i j
    by_cases h : i ≤ j
    · simpa [Cblk,h] using sign_cases (a i j)
    · simpa [Cblk,h] using sign_cases (b i j)
  · rename_i i j
    by_cases h : i ≤ j
    · simpa [D,h] using sign_cases (b i j)
    · rcases sign_cases (b i j) with hs | hs <;> simp [D,h,hs]

def Adapted (a b : Mask m) : BigMat := fromBlocks (U a b) (B a b) 0 (L a b)

theorem intertwine (a b : Mask m) :
    M a b * IntegralSpectrum.P = IntegralSpectrum.P * Adapted a b := by
  simp only [M, IntegralSpectrum.P, Adapted, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  rw [row_sums_equal]
  simp [U,L]

theorem U_charpoly (a b : Mask m) : (U a b).charpoly =
    ∏ i : Fin m, (X - C (sign (a i i) + sign (b i i))) := by
  rw [Matrix.charpoly_of_upperTriangular _ (U_upper a b)]
  simp [U,A,B]
theorem L_charpoly (a b : Mask m) : (L a b).charpoly = X^m :=
  IntegralSpectrum.strict_lower_charpoly _ (L_strictLower a b)

theorem even_charpoly (a b : Mask m) : (M a b).charpoly =
    (∏ i : Fin m, (X - C (sign (a i i) + sign (b i i)))) * X^m := by
  rw [charpoly_of_intertwine _ _ _ _ IntegralSpectrum.PPinv (intertwine a b),
    Adapted, Matrix.charpoly_fromBlocks_zero₂₁, U_charpoly, L_charpoly]

theorem even_injective : Function.Injective (fun ab : Mask m × Mask m => M ab.1 ab.2) := by
  intro a b h
  have hA : A a.1 = A b.1 := by simpa [M] using congrArg Matrix.toBlocks₁₁ h
  have hB : B a.1 a.2 = B b.1 b.2 := by simpa [M] using congrArg Matrix.toBlocks₁₂ h
  have hC : Cblk a.1 a.2 = Cblk b.1 b.2 := by simpa [M] using congrArg Matrix.toBlocks₂₁ h
  apply Prod.ext
  · funext i j
    exact sign_inj (congrFun (congrFun hA i) j)
  · funext i j
    apply sign_inj
    by_cases hh : i ≤ j
    · simpa [B,hh] using congrFun (congrFun hB i) j
    · simpa [Cblk,hh] using congrFun (congrFun hC i) j

noncomputable def evenFamily (m : ℕ) : Finset (Matrix (PairIndex m) (PairIndex m) ℤ) := by
  classical
  exact Finset.univ.image (fun ab : Mask m × Mask m => M ab.1 ab.2)

theorem even_card (m : ℕ) : (evenFamily m).card = 2^(2*m*m) := by
  classical
  unfold evenFamily
  rw [Finset.card_image_of_injective _ even_injective]
  simp only [Mask, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  ring

end even


section odd
variable {m : ℕ}
abbrev OddIndex (m : ℕ) := Sum (PairIndex m) Unit
abbrev Reordered (m : ℕ) := Sum (Sum (Fin m) Unit) (Fin m)
abbrev VecMask (m : ℕ) := Fin m → Bool
local notation "OddMat" => Matrix (OddIndex m) (OddIndex m) ℤ

def pairCol (p : VecMask m) : Matrix (PairIndex m) Unit ℤ :=
  fun i _ => Sum.elim (fun k => sign (p k)) (fun k => sign (p k)) i
def pairRow (q : VecMask m) : Matrix Unit (PairIndex m) ℤ :=
  fun _ j => Sum.elim (fun k => sign (q k)) (fun k => -sign (q k)) j
def pairColAdapted (p : VecMask m) : Matrix (PairIndex m) Unit ℤ :=
  fun i _ => Sum.elim (fun k => sign (p k)) (fun _ => 0) i
def pairRowAdapted (q : VecMask m) : Matrix Unit (PairIndex m) ℤ :=
  fun _ j => Sum.elim (fun _ => 0) (fun k => -sign (q k)) j
def singleton (z : Bool) : Matrix Unit Unit ℤ :=
  fun _ _ => sign z

def oddM (a b : Mask m) (p q : VecMask m) (z : Bool) : OddMat :=
  fromBlocks (M a b) (pairCol p) (pairRow q) (singleton z)

def oddP : OddMat := fromBlocks IntegralSpectrum.P 0 0 1
def oddQ : OddMat := fromBlocks IntegralSpectrum.Pinv 0 0 1

theorem oddPQ : oddP (m:=m) * oddQ = 1 := by
  simp [oddP,oddQ, Matrix.fromBlocks_multiply, IntegralSpectrum.PPinv, Matrix.fromBlocks_one]

theorem pairCol_intertwine (p : VecMask m) :
    pairCol p = IntegralSpectrum.P * pairColAdapted p := by
  ext i j
  cases i <;> simp [IntegralSpectrum.P, pairCol, pairColAdapted, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.one_apply]

theorem pairRow_intertwine (q : VecMask m) :
    pairRow q * IntegralSpectrum.P = pairRowAdapted q := by
  ext i j
  cases j <;> simp [IntegralSpectrum.P, pairRow, pairRowAdapted, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.one_apply]

def oddAdapted (a b : Mask m) (p q : VecMask m) (z : Bool) : OddMat :=
  fromBlocks (Adapted a b) (pairColAdapted p) (pairRowAdapted q) (singleton z)

theorem odd_intertwine (a b : Mask m) (p q : VecMask m) (z : Bool) :
    oddM a b p q z * oddP = oddP * oddAdapted a b p q z := by
  simp only [oddM,oddP,oddAdapted,fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.one_mul,Matrix.zero_mul, add_zero,zero_add]
  rw [intertwine, pairCol_intertwine, pairRow_intertwine]

def shuffle (m : ℕ) : OddIndex m ≃ Reordered m :=
  (Equiv.sumAssoc (Fin m) (Fin m) Unit).trans
    ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sumComm (Fin m) Unit)).trans
      (Equiv.sumAssoc (Fin m) Unit (Fin m)).symm)

def smallCol (p : VecMask m) : Matrix (Fin m) Unit ℤ := fun i _ => sign (p i)
def reorderedCross (a b : Mask m) (q : VecMask m) : Matrix (Sum (Fin m) Unit) (Fin m) ℤ :=
  fun i j => Sum.elim (fun k => B a b k j) (fun _ => -sign (q j)) i

def reorderedM (a b : Mask m) (p q : VecMask m) (z : Bool) :
    Matrix (Reordered m) (Reordered m) ℤ :=
  fromBlocks (fromBlocks (U a b) (smallCol p) 0 (singleton z))
    (reorderedCross a b q) 0 (L a b)

theorem odd_reindex (a b : Mask m) (p q : VecMask m) (z : Bool) :
    Matrix.reindex (shuffle m) (shuffle m) (oddAdapted a b p q z) =
    reorderedM a b p q z := by
  ext i j : 1
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [Matrix.reindex_apply, shuffle, oddAdapted, Adapted, reorderedM, smallCol,
      pairColAdapted, pairRowAdapted, reorderedCross, Equiv.sumAssoc, Equiv.sumCongr,
      Equiv.sumComm]

theorem singleton_charpoly (z : Bool) : (singleton z).charpoly = X - C (sign z) := by
  rw [Matrix.charpoly, Matrix.det_unique]
  simp [singleton]

theorem odd_charpoly (a b : Mask m) (p q : VecMask m) (z : Bool) :
    (oddM a b p q z).charpoly =
      ((∏ i : Fin m, (X - C (sign (a i i) + sign (b i i)))) * (X-C (sign z))) * X^m := by
  rw [charpoly_of_intertwine _ _ _ _ oddPQ (odd_intertwine a b p q z),
    ← Matrix.charpoly_reindex (shuffle m), odd_reindex, reorderedM,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁,
    U_charpoly, singleton_charpoly, L_charpoly]

theorem odd_entry_signs (a b : Mask m) (p q : VecMask m) (z : Bool) :
    ∀ i j, oddM a b p q z i j = 1 ∨ oddM a b p q z i j = -1 := by
  intro i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · simpa only [oddM, Matrix.fromBlocks_apply₁₁] using entry_signs a b (Sum.inl i) (Sum.inl j)
  · simpa only [oddM, Matrix.fromBlocks_apply₁₁] using entry_signs a b (Sum.inl i) (Sum.inr j)
  · exact sign_cases _
  · simpa only [oddM, Matrix.fromBlocks_apply₁₁] using entry_signs a b (Sum.inr i) (Sum.inl j)
  · simpa only [oddM, Matrix.fromBlocks_apply₁₁] using entry_signs a b (Sum.inr i) (Sum.inr j)
  · exact sign_cases _
  · exact sign_cases _
  · rcases sign_cases (q j) with hs | hs <;> simp [oddM,pairRow,hs]
  · exact sign_cases _

abbrev OddMask (m : ℕ) := (Mask m × Mask m) × (VecMask m × VecMask m) × Bool
def oddOfMask (x : OddMask m) : OddMat :=
  oddM x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2

theorem odd_injective : Function.Injective (oddOfMask (m:=m)) := by
  intro a b h
  have hab : M a.1.1 a.1.2 = M b.1.1 b.1.2 := by
    simpa [oddOfMask,oddM] using congrArg Matrix.toBlocks₁₁ h
  have hp : pairCol a.2.1.1 = pairCol b.2.1.1 := by
    simpa [oddOfMask,oddM] using congrArg Matrix.toBlocks₁₂ h
  have hq : pairRow a.2.1.2 = pairRow b.2.1.2 := by
    simpa [oddOfMask,oddM] using congrArg Matrix.toBlocks₂₁ h
  have hz : singleton a.2.2 = singleton b.2.2 := by
    simpa [oddOfMask,oddM] using congrArg Matrix.toBlocks₂₂ h
  apply Prod.ext
  · exact even_injective hab
  · apply Prod.ext
    · apply Prod.ext
      · funext i
        apply sign_inj
        exact congrFun (congrFun hp (Sum.inl i)) ()
      · funext i
        apply sign_inj
        exact congrFun (congrFun hq ()) (Sum.inl i)
    · apply sign_inj
      exact congrFun (congrFun hz ()) ()

noncomputable def oddFamily (m : ℕ) : Finset (Matrix (OddIndex m) (OddIndex m) ℤ) := by
  classical
  exact Finset.univ.image (oddOfMask (m:=m))

theorem odd_card (m : ℕ) : (oddFamily m).card = 2^(2*m*m+2*m+1) := by
  classical
  unfold oddFamily
  rw [Finset.card_image_of_injective _ odd_injective]
  simp only [OddMask, Mask, VecMask, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
  change 2^(m*m+m*m) * (2^(m+m) * 2^1) = 2^(2*m*m+2*m+1)
  rw [← pow_add, ← pow_add]
  congr 1; ring

end odd


/-- The characteristic polynomial has a full factorization into integer
linear factors, with multiplicity and the correct total number of roots. -/
def IntegralCharpoly (N : Matrix I I ℤ) : Prop :=
  ∃ d : I → ℤ, N.charpoly = ∏ i, (X - C (d i))

/-- All roots in every characteristic-zero field extension are integers.
The use of a cast ring hom also makes the statement meaningful for fields
of positive characteristic, with roots in the image of ℤ. -/
theorem root_is_integer {K : Type} [Field K] (N : Matrix I I ℤ)
    (h : IntegralCharpoly N) (z : K)
    (hz : N.charpoly.eval₂ (Int.castRingHom K) z = 0) :
    ∃ k : ℤ, z = (k : K) := by
  obtain ⟨d, h⟩ := h
  rw [h, Polynomial.eval₂_finset_prod] at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨d i, sub_eq_zero.mp ?_⟩
  simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] using hi

theorem even_integral {m : ℕ} (a b : Mask m) : IntegralCharpoly (M a b) := by
  refine ⟨Sum.elim (fun i => sign (a i i)+sign (b i i)) (fun _ => 0), ?_⟩
  rw [even_charpoly, Fintype.prod_sum_type]
  simp

theorem odd_integral {m : ℕ} (a b : Mask m) (p q : VecMask m) (z : Bool) :
    IntegralCharpoly (oddM a b p q z) := by
  refine ⟨Sum.elim (Sum.elim (fun i => sign (a i i)+sign (b i i)) (fun _ => 0))
    (fun _ => sign z), ?_⟩
  rw [odd_charpoly, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [mul_assoc, mul_comm, mul_left_comm]

theorem even_every (m : ℕ) (N : Matrix (PairIndex m) (PairIndex m) ℤ) (h : N ∈ evenFamily m) :
    (∀ i j, N i j = 1 ∨ N i j = -1) ∧ IntegralCharpoly N := by
  classical
  rw [evenFamily, Finset.mem_image] at h
  obtain ⟨⟨a,b⟩,_,rfl⟩ := h
  exact ⟨entry_signs a b, even_integral a b⟩

theorem odd_every (m : ℕ) (N : Matrix (OddIndex m) (OddIndex m) ℤ) (h : N ∈ oddFamily m) :
    (∀ i j, N i j = 1 ∨ N i j = -1) ∧ IntegralCharpoly N := by
  classical
  rw [oddFamily, Finset.mem_image] at h
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z⟩,_,rfl⟩ := h
  exact ⟨odd_entry_signs a b p q z, odd_integral a b p q z⟩

def matrixOfMask (f : I → I → Bool) : Matrix I I ℤ := fun i j => sign (f i j)
omit [Fintype I] [DecidableEq I] in
theorem matrixOfMask_inj : Function.Injective (@matrixOfMask I) := by
  intro f g h
  funext i j
  exact sign_inj (congrFun (congrFun h i) j)

noncomputable def allSigns (I : Type) [DecidableEq I] [Fintype I] :
    Finset (Matrix I I ℤ) := by
  classical
  exact Finset.univ.image (matrixOfMask (I:=I))

theorem allSigns_card (I : Type) [DecidableEq I] [Fintype I] :
    (allSigns I).card = 2^(Fintype.card I * Fintype.card I) := by
  classical
  unfold allSigns
  rw [Finset.card_image_of_injective _ matrixOfMask_inj]
  simp [Fintype.card_fun, ← pow_mul]

theorem mem_allSigns (N : Matrix I I ℤ) (h : ∀ i j, N i j = 1 ∨ N i j = -1) :
    N ∈ allSigns I := by
  classical
  rw [allSigns, Finset.mem_image]
  refine ⟨fun i j => decide (N i j = 1), Finset.mem_univ _, ?_⟩
  ext i j
  rcases h i j with hi | hi <;> simp [matrixOfMask, sign, hi]

noncomputable def integralSigns (I : Type) [DecidableEq I] [Fintype I] :
    Finset (Matrix I I ℤ) := by
  classical
  exact (allSigns I).filter IntegralCharpoly

theorem even_count_lower (m : ℕ) : 2^(2*m*m) ≤ (integralSigns (PairIndex m)).card := by
  classical
  rw [← even_card]
  apply Finset.card_le_card
  intro N h
  obtain ⟨hs,hc⟩ := even_every m N h
  exact Finset.mem_filter.mpr ⟨mem_allSigns N hs,hc⟩

theorem odd_count_lower (m : ℕ) : 2^(2*m*m+2*m+1) ≤ (integralSigns (OddIndex m)).card := by
  classical
  rw [← odd_card]
  apply Finset.card_le_card
  intro N h
  obtain ⟨hs,hc⟩ := odd_every m N h
  exact Finset.mem_filter.mpr ⟨mem_allSigns N hs,hc⟩

theorem all_order_even_odd_exponents (m : ℕ) :
    (2*m)*(2*m)/2 = 2*m*m ∧
    ((2*m+1)*(2*m+1)+1)/2 = 2*m*m+2*m+1 := by
  constructor
  · have h : (2*m)*(2*m) = 2*(2*m*m) := by ring
    rw [h]
    omega
  · have h : (2*m+1)*(2*m+1)+1 = 2*(2*m*m+2*m+1) := by ring
    rw [h]
    omega

theorem even_probability_lower (m : ℕ) :
    (allSigns (PairIndex m)).card ≤ 2^(2*m*m) * (integralSigns (PairIndex m)).card := by
  rw [allSigns_card]
  apply le_trans _ (Nat.mul_le_mul_left _ (even_count_lower m))
  rw [← pow_add]
  simp [PairIndex]
  ring_nf
  exact le_rfl

theorem odd_probability_lower (m : ℕ) :
    (allSigns (OddIndex m)).card ≤ 2^(2*m*m+2*m) * (integralSigns (OddIndex m)).card := by
  rw [allSigns_card]
  apply le_trans _ (Nat.mul_le_mul_left _ (odd_count_lower m))
  rw [← pow_add]
  simp [OddIndex,PairIndex]
  ring_nf
  exact le_rfl

#print axioms charpoly_of_intertwine
#print axioms even_charpoly
#print axioms odd_charpoly
#print axioms even_card
#print axioms odd_card
#print axioms root_is_integer
#print axioms even_every
#print axioms odd_every
#print axioms even_count_lower
#print axioms odd_count_lower
#print axioms even_probability_lower
#print axioms odd_probability_lower


/-- Integral linear factorization is independent of the enumeration of the
coordinate index set. -/
theorem reindex_integral {J : Type} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (N : Matrix I I ℤ) (h : IntegralCharpoly N) :
    IntegralCharpoly (Matrix.reindex e e N) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d ∘ e.symm, ?_⟩
  rw [Matrix.charpoly_reindex,hd]
  apply Fintype.prod_equiv e
  intro i
  simp

theorem reindex_count_le {J : Type} [Fintype J] [DecidableEq J]
    (e : I ≃ J) : (integralSigns I).card ≤ (integralSigns J).card := by
  classical
  rw [← Finset.card_image_of_injective (integralSigns I) (Matrix.reindex e e).injective]
  apply Finset.card_le_card
  intro N h
  rw [Finset.mem_image] at h
  obtain ⟨Q,hQ,rfl⟩ := h
  have hQ' := Finset.mem_filter.mp hQ
  refine Finset.mem_filter.mpr ⟨?_, reindex_integral e Q hQ'.2⟩
  have hs : ∀ i j, Q i j = 1 ∨ Q i j = -1 := by
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hQ'.1
    intro i j
    exact sign_cases _
  apply mem_allSigns
  intro i j
  simpa [Matrix.reindex_apply] using hs (e.symm i) (e.symm j)

/-- Uniform lower bound for every matrix order on the conventional Fin n
index set, including odd n. It is not merely a subsequence statement. -/
theorem all_n_count_lower (n : ℕ) :
    2^((n*n+1)/2) ≤ (integralSigns (Fin n)).card := by
  classical
  let m := n/2
  have hpar : n = 2*m ∨ n = 2*m+1 := by
    dsimp [m]
    omega
  rcases hpar with he | ho
  · let e : PairIndex m ≃ Fin n := Fintype.equivOfCardEq (by
      simp [PairIndex,he,two_mul])
    have hexp : (n*n+1)/2 = 2*m*m := by
      rw [he]
      have h : (2*m)*(2*m)+1 = 2*(2*m*m)+1 := by ring
      rw [h]
      omega
    rw [hexp]
    exact le_trans (even_count_lower m) (reindex_count_le e)
  · let e : OddIndex m ≃ Fin n := Fintype.equivOfCardEq (by
      simp [OddIndex, PairIndex,ho,two_mul])
    have hexp : (n*n+1)/2 = 2*m*m+2*m+1 := by
      rw [ho]
      exact (all_order_even_odd_exponents m).2
    rw [hexp]
    exact le_trans (odd_count_lower m) (reindex_count_le e)

/-- Thus probability under the uniform iid-sign law is at least
2^(-floor(n²/2)), in denominator-scaled integer arithmetic. -/
theorem all_n_probability_lower (n : ℕ) :
    (allSigns (Fin n)).card ≤ 2^(n*n/2) * (integralSigns (Fin n)).card := by
  rw [allSigns_card]
  apply le_trans _ (Nat.mul_le_mul_left _ (all_n_count_lower n))
  rw [← pow_add]
  simp only [Fintype.card_fin]
  have h : n*n = n*n/2 + (n*n+1)/2 := by omega
  rw [← h]

#print axioms all_n_count_lower
#print axioms all_n_probability_lower

end Vu.IntegralSpectrumAllOrders

