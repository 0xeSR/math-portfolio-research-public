module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section

/-!
# Finite linear exchange and rank-loss core for Vu 11.6

The augmentation proof in `notes/vu-11-6-vector-base-packing-proof.md`
uses a shortest exchange path. For one old independent family, order
the targeted vectors by the path and put untouched vectors last.
The simultaneous coordinate change has a triangular target block,
zero upper-right block, arbitrary lower-left block, and identity
lower-right block. The following theorems verify precisely that this
change preserves independence and span, and that the rank-loss
inequalities telescope.

The existence of the shortest path/reachable sets and their stated
coordinate conditions are external to this module. This is not an
end-to-end proof of the base-packing theorem or Vu 11.6.
-/

namespace Vu.StubbornVectorPacking

open scoped BigOperators
open Matrix

section Exchange

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Changing a finite independent family by a square coordinate matrix
of nonzero determinant preserves both independence and span. -/
theorem coordinate_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (hv : LinearIndependent K v)
    (C : Matrix ι ι K) (hC : C.det ≠ 0) :
    LinearIndependent K (fun j => ∑ i, C i j • v i) ∧
      Submodule.span K (Set.range (fun j => ∑ i, C i j • v i)) =
        Submodule.span K (Set.range v) := by
  let f := Fintype.linearCombination K v
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hv)
  have hcol := Matrix.linearIndependent_cols_of_det_ne_zero hC
  have hlin := hcol.map' f hf
  have hunit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hC)
  have hspan : Submodule.span K (Set.range C.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hunit)
  have hspan' :
      Submodule.span K (Set.range (f ∘ C.col)) =
      Submodule.span K (Set.range v) := by
    rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top]
    exact Fintype.range_linearCombination K v
  constructor
  · simpa only [f, Function.comp_def, Matrix.col_apply,
      Fintype.linearCombination_apply] using hlin
  · simpa only [f, Function.comp_def, Matrix.col_apply,
      Fintype.linearCombination_apply] using hspan'

/-- The converse determinant test, including necessity of a nonzero
affected coordinate for a single exchange. -/
theorem coordinate_change_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (hv : LinearIndependent K v) (C : Matrix ι ι K) :
    LinearIndependent K (fun j => ∑ i, C i j • v i) ↔ C.det ≠ 0 := by
  constructor
  · intro h
    let f := Fintype.linearCombination K v
    have h' : LinearIndependent K (f ∘ C.col) := by
      simpa only [f, Function.comp_def, Matrix.col_apply,
        Fintype.linearCombination_apply] using h
    have hcol := LinearIndependent.of_comp f h'
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det C).mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcol))
  · intro h
    exact (coordinate_change v hv C h).1

/-- A triangular set of simultaneous exchanges has a nonzero change
of coordinates determinant, even with arbitrary lower-left entries. -/
theorem triangular_block_det_ne_zero (p q : ℕ)
    (A : Matrix (Fin p) (Fin p) K) (B : Matrix (Fin q) (Fin p) K)
    (htri : ∀ i j, j < i → A i j = 0) (hdiag : ∀ i, A i i ≠ 0) :
    (Matrix.fromBlocks A 0 B (1 : Matrix (Fin q) (Fin q) K)).det ≠ 0 := by
  have ht : A.BlockTriangular id := fun {_ _} h => htri _ _ h
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_of_upperTriangular ht]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)

/-- The exact simultaneous exchange operation in the augmentation:
targeted coordinates in increasing path order, untouched coordinates
last. The untouched family stays unchanged and the resulting whole
family is independent with the same span. -/
theorem simultaneous_triangular_exchange (p q : ℕ)
    (v : Fin p ⊕ Fin q → V) (hv : LinearIndependent K v)
    (A : Matrix (Fin p) (Fin p) K) (B : Matrix (Fin q) (Fin p) K)
    (htri : ∀ i j, j < i → A i j = 0) (hdiag : ∀ i, A i i ≠ 0) :
    let C := Matrix.fromBlocks A 0 B (1 : Matrix (Fin q) (Fin q) K)
    let w := fun j => ∑ i, C i j • v i
    LinearIndependent K w ∧
      Submodule.span K (Set.range w) = Submodule.span K (Set.range v) ∧
      ∀ j : Fin q, w (Sum.inr j) = v (Sum.inr j) := by
  dsimp only
  let C := Matrix.fromBlocks A 0 B (1 : Matrix (Fin q) (Fin q) K)
  have hdet : C.det ≠ 0 := triangular_block_det_ne_zero p q A B htri hdiag
  have h := coordinate_change v hv C hdet
  refine ⟨h.1, h.2, ?_⟩
  intro j
  have hcol : C.col (Sum.inr j) = Pi.single (Sum.inr j) (1 : K) := by
    funext i
    cases i with
    | inl i => simp [C, Matrix.col_apply, Pi.single_apply]
    | inr i => simp [C, Matrix.col_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  change Fintype.linearCombination K v (C.col (Sum.inr j)) = _
  rw [hcol, Fintype.linearCombination_apply_single, one_smul]

/-- A single replacement is allowed exactly when the coefficient of
the removed basis vector is nonzero. -/
theorem single_exchange_iff (q : ℕ)
    (v : Fin 1 ⊕ Fin q → V) (hv : LinearIndependent K v)
    (a : K) (B : Matrix (Fin q) (Fin 1) K) :
    let C := Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 => a)) 0 B
      (1 : Matrix (Fin q) (Fin q) K)
    LinearIndependent K (fun j => ∑ i, C i j • v i) ↔ a ≠ 0 := by
  dsimp only
  rw [coordinate_change_iff v hv, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one, Matrix.det_fin_one]
  rfl

end Exchange

/-- If the maximal occupied family has fewer than s h indices,
and every reachable independent class has exactly r indices,
then the outside-reachable set is a strict rank-deficit witness. -/
theorem occupancy_deficit (s h r j occupied : ℕ)
    (hr : r ≤ h) (hc : occupied = j + s * r) (hm : occupied < s * h) :
    j < s * (h - r) := by
  have he : s * r + s * (h-r) = s*h := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  omega

/-- Iterating deletions of size at most s times the rank loss
costs at most s times the total rank loss. -/
theorem total_deletion_budget (s k : ℕ) (rank count : ℕ → ℕ)
    (hr : ∀ i, i < k → rank (i+1) ≤ rank i)
    (hc : ∀ i, i < k → count i ≤ s * (rank i - rank (i+1))) :
    ∑ i ∈ Finset.range k, count i ≤ s * (rank 0 - rank k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => hr i (by omega)) (fun i hi => hc i (by omega))
    have hstep := hc k (by omega)
    have hmono := hr k (by omega)
    have hle : rank k ≤ rank 0 := by
      have haux : ∀ j, j ≤ k → rank j ≤ rank 0 := by
        intro j hj
        induction j with
        | zero => exact le_rfl
        | succ j ihj => exact le_trans (hr j (by omega)) (ihj (by omega))
      exact haux k le_rfl
    have he : rank 0-rank k + (rank k-rank (k+1)) = rank 0-rank (k+1) := by omega
    rw [Finset.sum_range_succ, ← he, Nat.mul_add]
    exact Nat.add_le_add hprev hstep


section Reachable

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If coordinates of each reachable vector in an independent family
have support only on reachable family members, the reachable span
is exactly the span of those family members. -/
theorem reachable_span_eq {ι : Type*} [DecidableEq ι]
    (v : ι → V) (I R : Finset ι)
    (hc : ∀ x ∈ R, ∃ c : {i // i ∈ I} → K,
      v x = ∑ i, c i • v i ∧
      ∀ i, c i ≠ 0 → (i : ι) ∈ R) :
    Submodule.span K (v '' (R : Set ι)) =
      Submodule.span K (v '' ((R ∩ I : Finset ι) : Set ι)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, he, hs⟩ := hc x hx
    rw [he]
    apply Submodule.sum_mem
    intro i _
    by_cases hz : c i = 0
    · simp [hz]
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨i, Finset.mem_inter.mpr ⟨hs i hz, i.property⟩, rfl⟩
  · apply Submodule.span_mono
    exact Set.image_mono (fun _ h => Finset.mem_inter.mp h |>.1)

/-- Independence turns the reachable span equality into the precise
cardinality used in the augmenting-path obstruction. -/
theorem reachable_inter_card {ι : Type*} [DecidableEq ι]
    (v : ι → V) (I R : Finset ι)
    (hI : LinearIndepOn K v (I : Set ι))
    (hspan : Submodule.span K (v '' (R : Set ι)) =
      Submodule.span K (v '' ((R ∩ I : Finset ι) : Set ι))) :
    Module.finrank K (Submodule.span K (v '' (R : Set ι))) = (R ∩ I).card := by
  rw [hspan]
  have hsub : LinearIndepOn K v ((R ∩ I : Finset ι) : Set ι) :=
    hI.mono (fun _ h => Finset.mem_inter.mp h |>.2)
  have heq : Set.range (fun x : {i // i ∈ (R ∩ I)} => v x) =
      v '' ((R ∩ I : Finset ι) : Set ι) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← heq]
  have hli : LinearIndependent K (fun x : {i // i ∈ (R ∩ I)} => v x) := hsub
  exact (finrank_span_eq_card hli).trans (Fintype.card_coe (R ∩ I))

end Reachable

/-- Count the occupied indices once every unassigned index is reachable
and the intersections of the disjoint occupied families with the
reachable set have equal cardinality r. -/
theorem occupied_union_card {ι : Type*} [DecidableEq ι] [Fintype ι]
    (s r : ℕ) (I : Fin s → Finset ι) (R : Finset ι)
    (hd : ∀ a b, a ≠ b → Disjoint (I a) (I b))
    (hc : Finset.univ \ R ⊆ Finset.univ.biUnion I)
    (hr : ∀ j, (R ∩ I j).card = r) :
    (Finset.univ.biUnion I).card = (Finset.univ \ R).card + s*r := by
  classical
  let A := Finset.univ.biUnion I
  have hdiff : A \ R = Finset.univ \ R := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨hc hx, (Finset.mem_sdiff.mp hx).2⟩
  have hinter : A ∩ R = Finset.univ.biUnion (fun j => R ∩ I j) := by
    ext x
    simp only [A, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hx⟩
      exact ⟨j, hx, hj⟩
    · rintro ⟨j, hx, hj⟩
      exact ⟨⟨j, hj⟩, hx⟩
  have hdisj : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
      (fun j => R ∩ I j) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact Finset.disjoint_left.mp (hd a b hab) (Finset.mem_inter.mp hxa).2
      (Finset.mem_inter.mp hxb).2
  have hcount : (A ∩ R).card = s*r := by
    rw [hinter, Finset.card_biUnion hdisj]
    simp [hr, Nat.nsmul_eq_mul]
  have hsplit := Finset.card_sdiff_add_card_inter A R
  rw [hdiff, hcount] at hsplit
  exact hsplit.symm

/-- Integer inequalities underlying the balanced split in exact
interpolation compression. -/
theorem balanced_split_bounds (m : ℕ) (hm : 2 ≤ m) :
    let a := m/2
    let b := m-a
    0 < a ∧ 0 < b ∧ a+b=m ∧ 3*a≥m ∧ 3*b≥m ∧
      4*(a+1) ≤ 3*(m+1) ∧ 4*(b+1) ≤ 3*(m+1) := by
  dsimp only
  omega

/-- The two constant comparisons used in interpolation counting,
in exact rational-power form. -/
theorem interpolation_constant_checks :
    (8 : ℚ)^3 > 4 * 5^3 ∧ (4 : ℕ)^32 > 2^13 * 3^32 := by
  norm_num

#print axioms coordinate_change
#print axioms coordinate_change_iff
#print axioms simultaneous_triangular_exchange
#print axioms single_exchange_iff
#print axioms occupancy_deficit
#print axioms total_deletion_budget
#print axioms reachable_span_eq
#print axioms reachable_inter_card
#print axioms occupied_union_card
#print axioms balanced_split_bounds
#print axioms interpolation_constant_checks

end Vu.StubbornVectorPacking
