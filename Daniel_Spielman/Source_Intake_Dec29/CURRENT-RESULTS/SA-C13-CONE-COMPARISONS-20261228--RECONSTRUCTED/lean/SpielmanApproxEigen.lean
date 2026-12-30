import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
open Matrix Finset
open scoped InnerProductSpace
namespace DiagonalGap
abbrev W (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def applyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : W n →L[ℝ] W n :=
  Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) A

lemma eigen_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (j : Fin n) :
    applyMat A (hA.eigenvectorBasis j) = hA.eigenvalues j • hA.eigenvectorBasis j := by
  ext i
  change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) A (hA.eigenvectorBasis j)).ofLp i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  exact congrFun (hA.mulVec_eigenvectorBasis j) i

lemma eigen_coords {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (y : W n) (lam : ℝ) (j : Fin n) :
    hA.eigenvectorBasis.repr (applyMat A y - lam • y) j =
      (hA.eigenvalues j - lam) * hA.eigenvectorBasis.repr y j := by
  rw [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply]
  simp only [OrthonormalBasis.repr_apply_apply,smul_eq_mul]
  have hs := (Matrix.isHermitian_iff_isSymmetric.mp hA) (hA.eigenvectorBasis j) y
  change ⟪applyMat A (hA.eigenvectorBasis j),y⟫_ℝ =
    ⟪hA.eigenvectorBasis j,applyMat A y⟫_ℝ at hs
  erw [← hs,eigen_apply hA j,real_inner_smul_left]
  ring_nf <;> rfl

theorem approximate_eigen_near {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (y : W n) (hy : y≠0) (lam eps : ℝ) (heps : 0≤eps)
    (hres : ‖applyMat A y-lam • y‖≤eps*‖y‖) :
    ∃ j : Fin n, |hA.eigenvalues j-lam|≤eps := by
  classical
  by_contra! hh
  let b := hA.eigenvectorBasis
  let z := b.repr y
  have hz : z≠0 := by
    intro hz
    exact hy (b.repr.injective (by simpa [z] using hz))
  have hj : ∃ j : Fin n, z j≠0 := by
    by_contra! H
    apply hz
    ext j
    exact H j
  obtain ⟨j,hj⟩ := hj
  have hnEq (x : W n) : ‖x‖^2 = ∑ i, (b.repr x i)^2 := by
    rw [← b.repr.norm_map x,EuclideanSpace.real_norm_sq_eq]
  have hr : ‖applyMat A y-lam•y‖^2 =
      ∑ i, (hA.eigenvalues i-lam)^2*(z i)^2 := by
    rw [hnEq]
    simp_rw [show ∀ i, (b.repr (applyMat A y-lam•y) i) =
      (hA.eigenvalues i-lam)*z i from eigen_coords hA y lam,mul_pow]
  have hsq (i : Fin n) : eps^2 < (hA.eigenvalues i-lam)^2 := by
    have hlt := sq_lt_sq' (by linarith [abs_nonneg (hA.eigenvalues i-lam), hh i]) (hh i)
    simpa only [sq_abs] using hlt
  have hsum : (∑ i, eps^2*(z i)^2) < ∑ i, (hA.eigenvalues i-lam)^2*(z i)^2 := by
    apply sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_right (hsq i).le (sq_nonneg _)
    · exact ⟨j,mem_univ _,mul_lt_mul_of_pos_right (hsq j) (sq_pos_of_ne_zero hj)⟩
  rw [← mul_sum,← hnEq y,← hr] at hsum
  have hn : 0≤‖applyMat A y-lam•y‖ := norm_nonneg _
  have hs : ‖applyMat A y-lam•y‖^2≤(eps*‖y‖)^2 := by gcongr
  rw [mul_pow] at hs
  linarith

#print axioms approximate_eigen_near
end DiagonalGap
