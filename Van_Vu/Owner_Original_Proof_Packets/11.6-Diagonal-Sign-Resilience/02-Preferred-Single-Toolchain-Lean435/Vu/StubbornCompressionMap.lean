module

public import Vu.StubbornBasePacking
public import Vu.StubbornProjectionExistence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section

/-!
# Exact interpolation compression map

The selected columns R span a space U of dimension h; select h
output coordinates projecting injectively on U. The compression
retains input coordinates outside R and these h outputs.
This file formalizes its surjectivity, kernel factorization, right
inverse, and the sign-cube preservation. No probability or Fourier
hypothesis is needed for these algebraic steps.
-/

namespace Vu.StubbornCompressionMap

open scoped BigOperators
open Vu.StubbornBasePacking Vu.StubbornProjectionExistence

variable {K : Type*} [Field K]

/-- Extend a vector of coordinates on a finite set by zero. -/
def extend {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : {i // i∈S} → K) (i : ι) : K :=
  if hi : i∈S then a ⟨i,hi⟩ else 0

@[simp] theorem extend_in {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : {i // i∈S} → K) (i : {i // i∈S}) :
    extend S a i = a i := by
  simp [extend,i.property]

theorem extend_out {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : {i // i∈S} → K) (i : ι) (hi : i∉S) :
    extend S a i = 0 := by simp [extend,hi]

theorem combination_extend {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] (v : ι → V)
    (S : Finset ι) (a : {i // i∈S} → K) :
    Fintype.linearCombination K v (extend S a) =
      Fintype.linearCombination K (fun i : {i // i∈S} => v i) a := by
  classical
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
  calc
    ∑ i, extend S a i • v i = ∑ i ∈ S, extend S a i • v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [extend_out S a i hi]
    _ = ∑ i : {i // i∈S}, extend S a i • v i :=
      Finset.sum_subtype S (fun _ => Iff.rfl) _
    _ = _ := by simp

variable {m p : ℕ}

/-- Use column linear combination as the matrix action (equal to mulVec). -/
def act (B : Matrix (Fin m) (Fin p) K) : (Fin p → K) →ₗ[K] (Fin m → K) :=
  Fintype.linearCombination K B.col

theorem act_apply (B : Matrix (Fin m) (Fin p) K) (x : Fin p → K) (i : Fin m) :
    act B x i = ∑ j, B i j*x j := by
  simp [act,Fintype.linearCombination_apply,mul_comm]

/-- The remaining columns span exactly the images of vectors
supported on R. -/
theorem act_supported (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (x : Fin p → K)
    (hx : ∀ i, i∉R → x i=0) :
    act B x ∈ Submodule.span K (B.col '' (R : Set (Fin p))) := by
  classical
  have he : extend R (fun i : {i // i∈R} => x i) = x := by
    funext i
    by_cases hi : i∈R
    · simp [extend,hi]
    · simp [extend,hi,hx i hi]
  rw [← he,act,combination_extend,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,i.property,rfl⟩)

/-- Every vector in the remaining column span is the image of a
vector supported on R. -/
theorem exists_supported_act (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (u : Fin m → K)
    (hu : u∈Submodule.span K (B.col '' (R : Set (Fin p)))) :
    ∃ x : Fin p → K, (∀ i, i∉R → x i=0) ∧ act B x=u := by
  classical
  have he : Set.range (fun i : {i // i∈R} => B.col i) = B.col '' (R : Set (Fin p)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [← he,← Fintype.range_linearCombination] at hu
  obtain ⟨c,hc⟩ := hu
  refine ⟨extend R c,fun i hi => extend_out R c i hi,?_⟩
  rw [act,combination_extend]
  exact hc

def project {h : ℕ} (I : Fin h ↪ Fin m) : (Fin m → K) →ₗ[K] (Fin h → K) where
  toFun x := fun i => x (I i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_span_surj (U : Submodule K (Fin m → K)) (I : Fin (Module.finrank K U) ↪ Fin m)
    (hinj : Set.InjOn (coordProject I) (U : Set (Fin m → K))) :
    Function.Surjective ((project I).comp U.subtype : U →ₗ[K] Fin (Module.finrank K U) → K) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun])).mp
  intro x y he
  apply Subtype.ext
  exact hinj x.property y.property he

/-- The compression map retains deleted coordinates followed by
the selected output coordinates of B. -/
noncomputable def compressMap {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m) :
    (Fin p → K) →ₗ[K] (Fin ((Finset.univ \ R).card+h) → K) where
  toFun x := Fin.append
    (fun j => x ((Finset.univ \ R).equivFin.symm j)) (project I (act B x))
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.append_left]
    · intro j
      simp [Fin.append_right]
  map_smul' c x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.append_left]
    · intro j
      simp [Fin.append_right]

@[simp] theorem compress_left {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m) (x : Fin p → K)
    (j : Fin (Finset.univ \ R).card) :
    compressMap B R I x (Fin.castAdd h j) = x ((Finset.univ \ R).equivFin.symm j) := by
  simp [compressMap, Fin.append_left]

@[simp] theorem compress_right {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m) (x : Fin p → K) (j : Fin h) :
    compressMap B R I x (Fin.natAdd (Finset.univ \ R).card j) = act B x (I j) := by
  simp [compressMap, Fin.append_right,project]

/-- Surjectivity from the deleted coordinates and the equal-rank
injective projection of the remaining column span. -/
theorem compress_surjective (B : Matrix (Fin m) (Fin p) K) (R : Finset (Fin p))
    (I : Fin (rankOn (K:=K) B.col R) ↪ Fin m)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K))) :
    Function.Surjective (compressMap B R I) := by
  classical
  let U := Submodule.span K (B.col '' (R : Set (Fin p)))
  let J := Finset.univ \ R
  intro z
  let x₀ := extend (K:=K) J (fun j : {i // i∈J} => z (Fin.castAdd (rankOn (K:=K) B.col R) (J.equivFin j)))
  let w := fun j : Fin (rankOn (K:=K) B.col R) =>
    z (Fin.natAdd J.card j) - act B x₀ (I j)
  have hsurj := project_span_surj U I hinj
  obtain ⟨u,hu⟩ := hsurj w
  obtain ⟨x₁,hx₁,he₁⟩ := exists_supported_act B R u u.property
  refine ⟨x₀+x₁,?_⟩
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [compress_left]
    change x₀ (J.equivFin.symm j) + x₁ (J.equivFin.symm j) = _
    have hn : (J.equivFin.symm j : Fin p)∉R :=
      (Finset.mem_sdiff.mp (J.equivFin.symm j).property).2
    rw [hx₁ _ hn,add_zero]
    simp [x₀]
  · intro j
    rw [compress_right,map_add]
    change act B x₀ (I j)+act B x₁ (I j)=_
    rw [he₁]
    have h := congrFun hu j
    change (u : Fin m → K) (I j) = w j at h
    rw [h]
    simp [w,J]

/-- If compression annihilates x, B annihilates x. -/
theorem compress_ker_le (B : Matrix (Fin m) (Fin p) K) (R : Finset (Fin p))
    (I : Fin (rankOn (K:=K) B.col R) ↪ Fin m)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K))) :
    LinearMap.ker (compressMap B R I) ≤ LinearMap.ker (act B) := by
  intro x hx
  have hx0 : compressMap B R I x=0 := LinearMap.mem_ker.mp hx
  have hxj : ∀ i, i∉R → x i=0 := by
    intro i hi
    let J := Finset.univ \ R
    let j : {i // i∈J} := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have he := congrFun hx0 (Fin.castAdd (rankOn (K:=K) B.col R) (J.equivFin j))
    rw [compress_left] at he
    simpa [J,j] using he
  have hspan := act_supported B R x hxj
  have hproj : coordProject I (act B x) = coordProject I (0 : Fin m → K) := by
    funext j
    have he := congrFun hx0 (Fin.natAdd (Finset.univ \ R).card j)
    rw [compress_right] at he
    exact he
  exact LinearMap.mem_ker.mpr (hinj hspan (Submodule.zero_mem _) hproj)

/-- Compression is onto and admits a linear right inverse Q;
the original action factors as BQ followed by T. -/
theorem compress_factorization (B : Matrix (Fin m) (Fin p) K) (R : Finset (Fin p))
    (I : Fin (rankOn (K:=K) B.col R) ↪ Fin m)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K))) :
    ∃ Q : (Fin ((Finset.univ \ R).card+rankOn (K:=K) B.col R) → K) →ₗ[K] (Fin p → K),
      (compressMap B R I).comp Q=LinearMap.id ∧
      act B = ((act B).comp Q).comp (compressMap B R I) := by
  let T := compressMap B R I
  have hs := compress_surjective B R I hinj
  obtain ⟨Q,hQ⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨Q,hQ,?_⟩
  apply LinearMap.ext
  intro x
  have he : T (x-Q (T x))=0 := by
    rw [map_sub]
    have ht := congrArg (fun F : _ →ₗ[K] _ => F (T x)) hQ
    change T (Q (T x)) = T x at ht
    rw [ht,sub_self]
  have hb := compress_ker_le B R I hinj (LinearMap.mem_ker.mpr he)
  have h := LinearMap.mem_ker.mp hb
  rw [map_sub] at h
  exact sub_eq_zero.mp h


/-- A canonical ordering of the chosen output-coordinate set,
depending only on the set itself. -/
noncomputable def outputEmbedding (I : Finset (Fin m)) : Fin I.card ↪ Fin m :=
  I.equivFin.symm.toEmbedding.trans (subsetEmbedding I)

theorem exists_selected_rows (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) :
    ∃ I : Finset (Fin m), I.card=rankOn (K:=K) B.col R ∧
      Set.InjOn (coordProject (outputEmbedding I))
        (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K)) := by
  classical
  let U := Submodule.span K (B.col '' (R : Set (Fin p)))
  obtain ⟨a,ha⟩ := exists_injective_coordinate_projection U
  let I := Finset.univ.image a
  refine ⟨I,?_,?_⟩
  · rw [Finset.card_image_of_injective _ a.injective]
    simp [rankOn,U]
  · intro x hx y hy he
    apply ha hx hy
    funext j
    have hj : a j∈I := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have h := congrFun he (I.equivFin ⟨a j,hj⟩)
    simpa [coordProject,outputEmbedding,subsetEmbedding] using h

theorem compress_surjective_at_rank {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (hr : h=rankOn (K:=K) B.col R)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K))) :
    Function.Surjective (compressMap B R I) := by
  subst h
  exact compress_surjective B R I hinj

theorem compress_ker_le_at_rank {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (hr : h=rankOn (K:=K) B.col R)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K))) :
    LinearMap.ker (compressMap B R I) ≤ LinearMap.ker (act B) := by
  subst h
  exact compress_ker_le B R I hinj

/-- Right inverse chosen as a function solely of T, with a zero
default when T is not onto. -/
noncomputable def chosenRightInverse {a b : ℕ}
    (T : (Fin a → K) →ₗ[K] (Fin b → K)) : (Fin b → K) →ₗ[K] (Fin a → K) :=
  open Classical in
  if h : Function.Surjective T then
    Classical.choose (T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h))
  else 0

theorem chosenRightInverse_spec {a b : ℕ} (T : (Fin a → K) →ₗ[K] (Fin b → K))
    (h : Function.Surjective T) : T.comp (chosenRightInverse T)=LinearMap.id := by
  classical
  unfold chosenRightInverse
  rw [dif_pos h]
  exact Classical.choose_spec
    (T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h))

/-- B factors through the canonical choice of right inverse. -/
theorem compress_chosen_factorization {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (hr : h=rankOn (K:=K) B.col R)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K))) :
    let T := compressMap B R I
    let Q := chosenRightInverse T
    T.comp Q=LinearMap.id ∧ act B=((act B).comp Q).comp T := by
  dsimp only
  let T := compressMap B R I
  let Q := chosenRightInverse T
  have hQ : T.comp Q=LinearMap.id :=
    chosenRightInverse_spec T (compress_surjective_at_rank B R I hr hinj)
  refine ⟨hQ,?_⟩
  apply LinearMap.ext
  intro x
  have he : T (x-Q (T x))=0 := by
    rw [map_sub]
    have ht := congrArg (fun F : _ →ₗ[K] _ => F (T x)) hQ
    change T (Q (T x)) = T x at ht
    rw [ht,sub_self]
  have hb := compress_ker_le_at_rank B R I hr hinj (LinearMap.mem_ker.mpr he)
  have h := LinearMap.mem_ker.mp hb
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- The retained-coordinate map depends only on R, I and the
selected rows of B, as required by the interpolation encoding. -/
theorem compressMap_eq_of_selected_rows {h : ℕ} (B C : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (he : ∀ i : Fin h, ∀ j : Fin p, B (I i) j=C (I i) j) :
    compressMap B R I=compressMap C R I := by
  apply LinearMap.ext
  intro x
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [compress_left,compress_left]
  · intro j
    rw [compress_right,compress_right,act_apply,act_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [he])

/-- Sign inputs whose full outputs are signs remain sign vectors
after retaining the input coordinates and selected outputs. -/
theorem compress_sign {h : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m) (x : Fin p → ℝ)
    (hx : ∀ i, x i = -1 ∨ x i = 1)
    (hy : ∀ i, act B x i = -1 ∨ act B x i = 1) :
    ∀ j, compressMap B R I x j = -1 ∨ compressMap B R I x j = 1 := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [compress_left]
    exact hx _
  · intro i
    rw [compress_right]
    exact hy _

/-- Coordinate transpose of a linear map, acting on row vectors. -/
noncomputable def transposeMap {a b : ℕ} (T : (Fin a → K) →ₗ[K] (Fin b → K)) :
    (Fin b → K) →ₗ[K] (Fin a → K) :=
  (LinearMap.toMatrix' T).transpose.toLin'

theorem transpose_comp {a b c : ℕ} (T : (Fin b → K) →ₗ[K] (Fin c → K))
    (Q : (Fin a → K) →ₗ[K] (Fin b → K)) :
    transposeMap (T.comp Q)= (transposeMap Q).comp (transposeMap T) := by
  simp only [transposeMap,LinearMap.toMatrix'_comp,Matrix.transpose_mul,Matrix.toLin'_mul]

@[simp] theorem transpose_id (a : ℕ) :
    transposeMap (LinearMap.id : (Fin a → K) →ₗ[K] Fin a → K) = LinearMap.id := by
  simp [transposeMap]

theorem act_eq_toLin' (B : Matrix (Fin m) (Fin p) K) : act B = B.toLin' := by
  apply LinearMap.ext
  intro x
  funext i
  rw [act_apply]
  rfl

theorem transpose_act_single (B : Matrix (Fin m) (Fin p) K) (i : Fin m) :
    transposeMap (act B) (Pi.single i 1) = B.row i := by
  rw [act_eq_toLin']
  simp [transposeMap,Matrix.toLin'_apply,Matrix.mulVec, dotProduct,Pi.single_apply,
    Matrix.row_apply]

/-- Transposing the compressed factorization shows the current
row vectors belong to the row image of T, with explicit coordinates
Qᵀb. This is the state-invariant needed in recursive interpolation. -/
theorem row_factorization {h : ℕ} (B : Matrix (Fin m) (Fin p) K)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (hr : h=rankOn (K:=K) B.col R)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span K (B.col '' (R : Set (Fin p))) : Set (Fin m → K)))
    (j : Fin m) :
    let T := compressMap B R I
    let Q := chosenRightInverse T
    B.row j = transposeMap T (transposeMap Q (B.row j)) := by
  dsimp only
  have hf := (compress_chosen_factorization B R I hr hinj).2
  have ht := congrArg transposeMap hf
  rw [transpose_comp,transpose_comp] at ht
  have he := congrArg (fun F : (Fin m→K)→ₗ[K](Fin p→K) => F (Pi.single j 1)) ht
  simpa only [transpose_act_single,LinearMap.comp_apply] using he


/-- Transposed coordinates pair with the original action. -/
theorem transpose_dot {a b : ℕ} (T : (Fin a → K) →ₗ[K] (Fin b → K))
    (y : Fin b → K) (x : Fin a → K) :
    (∑ i, transposeMap T y i*x i) = ∑ i, y i*T x i := by
  change dotProduct (transposeMap T y) x = dotProduct y (T x)
  rw [transposeMap,Matrix.toLin'_apply,Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec]
  have he := Matrix.toLin'_toMatrix' T
  exact congrArg (dotProduct y) (LinearMap.congr_fun he x)

#print axioms compress_surjective
#print axioms compress_ker_le
#print axioms compress_factorization
#print axioms exists_selected_rows
#print axioms compress_chosen_factorization
#print axioms compressMap_eq_of_selected_rows
#print axioms compress_sign
#print axioms transpose_comp
#print axioms row_factorization
#print axioms transpose_dot

end Vu.StubbornCompressionMap
