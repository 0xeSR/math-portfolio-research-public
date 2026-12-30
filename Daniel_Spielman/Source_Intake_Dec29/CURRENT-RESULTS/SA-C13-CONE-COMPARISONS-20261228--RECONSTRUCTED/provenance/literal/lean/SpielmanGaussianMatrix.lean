import SpielmanGaussianModel
import SpielmanGaussianNormExpectation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace NNReal ENNReal
namespace SmoothedGaussian
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Flat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

noncomputable def flatMatrix (n : ℕ) : Flat n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun g := fun i j => g (i,j)
  map_add' g h := by ext i j; rfl
  map_smul' c g := by ext i j; rfl

noncomputable def operator (n : ℕ) : Flat n →ₗ[ℝ] (Vec n →L[ℝ] Vec n) :=
  (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.comp (flatMatrix n)

noncomputable def coefficient {n : ℕ} (x y : Vec n) : Flat n :=
  WithLp.toLp 2 (fun p : Fin n × Fin n => y p.1 * x p.2)

lemma inner_operator {n : ℕ} (g : Flat n) (x y : Vec n) :
    @inner ℝ _ _ y (operator n g x) = normalCoord (coefficient x y) g := by
  unfold normalCoord
  simp only [PiLp.inner_apply]
  have hg (i : Fin n) : operator n g x i = ∑ j, g (i,j) * x j := by
    change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (flatMatrix n g) x).ofLp i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  change (∑ i, operator n g x i * y i) = ∑ p : Fin n × Fin n, (y p.1 * x p.2) * g p
  simp_rw [hg, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma coefficient_sqnorm {n : ℕ} (x y : Vec n) :
    ‖coefficient x y‖^2 = ‖x‖^2*‖y‖^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin n, ∑ j : Fin n, (y i*x j)^2) =
    (∑ j : Fin n, (x j)^2)*(∑ i : Fin n, (y i)^2)
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

lemma coefficient_norm_le {n : ℕ} (x y : Vec n) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    ‖coefficient x y‖≤1 := by
  have h : ‖x‖^2 * ‖y‖^2 ≤ 1 := by
    have hx' : ‖x‖^2≤1 := by nlinarith [norm_nonneg x]
    have hy' : ‖y‖^2≤1 := by nlinarith [norm_nonneg y]
    simpa using mul_le_mul hx' hy' (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
  rw [← coefficient_sqnorm x y] at h
  nlinarith [norm_nonneg (coefficient x y)]

theorem expected_gaussian_matrix_norm (n : ℕ) (hn : 0<n) :
    Integrable (fun g : Flat n => ‖operator n g‖) (isotropic 1) ∧
      (∫ g : Flat n, ‖operator n g‖ ∂isotropic 1) ≤ 32*Real.sqrt n := by
  have hm : AEStronglyMeasurable (fun g : Flat n => ‖operator n g‖) (isotropic 1) :=
    ((operator n).continuous_of_finiteDimensional.norm).aestronglyMeasurable
  have hd : 0 < Module.finrank ℝ (Vec n) := by simpa using hn
  have hmgf (x y : Vec n) (hx : ‖x‖≤1) (hy : ‖y‖≤1) (t : ℝ) :
      Integrable (fun g : Flat n => Real.exp (t*⟪y,operator n g x⟫_ℝ)) (isotropic 1) ∧
      (∫ g : Flat n, Real.exp (t*⟪y,operator n g x⟫_ℝ) ∂isotropic 1) ≤ Real.exp (t^2/2) := by
    simp_rw [inner_operator]
    exact coord_mgf (coefficient x y) (coefficient_norm_le x y hx hy) t
  simpa using GaussianNorm.expected_norm_of_mgf (isotropic (ι:=Fin n × Fin n) 1)
    (fun g => operator n g) hd hm hmgf

#print axioms expected_gaussian_matrix_norm
noncomputable def col {n : ℕ} (g : Flat n) (j : Fin n) : Vec n := WithLp.toLp 2 (fun i => g (i,j))

noncomputable def colTransform {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) : Flat n →ₗ[ℝ] Flat n where
  toFun g := WithLp.toLp 2 (fun p : Fin n × Fin n => (U (col g p.2)) p.1)
  map_add' g h := by
    ext p
    have he : col (g+h) p.2 = col g p.2+col h p.2 := by ext i; rfl
    change (U (col (g+h) p.2)) p.1 = (U (col g p.2)) p.1 + (U (col h p.2)) p.1
    rw [he,map_add]
    rfl
  map_smul' c g := by
    ext p
    have he : col (c • g) p.2 = c • col g p.2 := by ext i; rfl
    change (U (col (c • g) p.2)) p.1 = c * (U (col g p.2)) p.1
    rw [he,map_smul]
    rfl

lemma col_transform_col {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (g : Flat n) (j : Fin n) :
    col (colTransform U g) j = U (col g j) := by ext i; rfl

lemma norm_flat_eq_cols {n : ℕ} (g : Flat n) : ‖g‖^2 = ∑ j, ‖col g j‖^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

noncomputable def colIso {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) : Flat n ≃ₗᵢ[ℝ] Flat n where
  __ := colTransform U
  invFun := colTransform U.symm
  left_inv g := by
    ext p
    change (U.symm (col (colTransform U g) p.2)) p.1 = g p
    rw [col_transform_col,U.symm_apply_apply]
    rfl
  right_inv g := by
    ext p
    change (U (col (colTransform U.symm g) p.2)) p.1 = g p
    rw [col_transform_col,U.apply_symm_apply]
    rfl
  norm_map' g := by
    change ‖colTransform U g‖ = ‖g‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_flat_eq_cols, norm_flat_eq_cols]
    simp_rw [col_transform_col,U.norm_map]

lemma colIso_gaussian_invariance {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (v : ℝ≥0) :
    (isotropic (ι:=Fin n × Fin n) v).map (colIso U) = isotropic v :=
  isotropic_map_isometry v (colIso U)

lemma apply_operator_columns {n : ℕ} (g : Flat n) (x : Vec n) :
    operator n g x = ∑ j : Fin n, x j • col g j := by
  ext i
  change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (flatMatrix n g) x).ofLp i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec,dotProduct,flatMatrix,LinearMap.coe_mk,AddHom.coe_mk]
  rw [show (∑ j : Fin n, x j • col g j).ofLp i = ∑ j : Fin n, x j * g (i,j) by
    simp [col, PiLp.smul_apply]]
  apply sum_congr rfl
  intro j _
  ring

lemma operator_col_iso {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (g : Flat n) (x : Vec n) :
    operator n (colIso U g) x = U (operator n g x) := by
  rw [apply_operator_columns,apply_operator_columns,map_sum]
  apply sum_congr rfl
  intro j _
  change x j • col (colTransform U g) j = U (x j • col g j)
  rw [col_transform_col,map_smul]

#print axioms colIso_gaussian_invariance
#print axioms operator_col_iso

end SmoothedGaussian
