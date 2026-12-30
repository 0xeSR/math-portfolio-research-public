import SpielmanApproxEigen
import Mathlib.Tactic
open Matrix Finset
open scoped InnerProductSpace
namespace DiagonalGap
noncomputable def delete {n : ℕ} (i : Fin (n+1)) (z : W (n+1)) : W n :=
  WithLp.toLp 2 (fun j : Fin n => z (i.succAbove j))

lemma norm_delete_sq {n : ℕ} (i : Fin (n+1)) (z : W (n+1)) :
    ‖z‖^2 = (z i)^2 + ‖delete i z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succAbove _ i]
  rfl

lemma norm_delete_le {n : ℕ} (i : Fin (n+1)) (z : W (n+1)) :
    ‖delete i z‖ ≤ ‖z‖ := by
  have h := norm_delete_sq i z
  nlinarith [norm_nonneg (delete i z),norm_nonneg z,sq_nonneg (z i)]

lemma norm_delete_eq {n : ℕ} (i : Fin (n+1)) (z : W (n+1)) (h : z i=0) :
    ‖delete i z‖=‖z‖ := by
  have hh := norm_delete_sq i z
  rw [h,zero_pow (by decide : 2≠0),zero_add] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh.symm

def minor {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    Matrix (Fin n) (Fin n) ℝ := A.submatrix i.succAbove i.succAbove

lemma delete_mat {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1))
    (z : W (n+1)) (hz : z i=0) :
    applyMat (minor A i) (delete i z) = delete i (applyMat A z) := by
  ext j
  change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (minor A i) (delete i z)).ofLp j =
    (Matrix.toEuclideanCLM (n:=Fin (n+1)) (𝕜:=ℝ) A z).ofLp (i.succAbove j)
  rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM]
  change (∑ k : Fin n, A (i.succAbove j) (i.succAbove k) * z (i.succAbove k)) =
    ∑ k : Fin (n+1), A (i.succAbove j) k * z k
  rw [Fin.sum_univ_succAbove _ i,hz,mul_zero,zero_add]

lemma delete_sub_smul {n : ℕ} (i : Fin (n+1)) (a b : W (n+1)) (c : ℝ) :
    delete i (a-c•b)=delete i a-c•delete i b := by ext j; rfl

lemma local_vector_norm {n : ℕ} (i : Fin (n+1)) (u v : W (n+1)) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (huv : ⟪u,v⟫_ℝ=0) (hui : u i≠0) :
    let z := v - (v i/u i) • u
    z i=0 ∧ 1≤‖z‖ := by
  dsimp only
  constructor
  · change v i - (v i/u i)*u i=0
    field_simp <;> ring
  · have hh : ⟪v,(v i/u i) • u⟫_ℝ=0 := by
      rw [real_inner_smul_right]
      have h : ⟪v,u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
      rw [h,mul_zero]
    rw [← Real.sqrt_one]
    apply (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
    rw [norm_sub_sq_real,hh,hv]
    norm_num
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem nearby_minor_eigenvalue {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsHermitian) (i : Fin (n+1)) (u v : W (n+1))
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : ⟪u,v⟫_ℝ=0) (hui : u i≠0)
    (l k eps : ℝ) (heps : 0≤eps) (hgap : |k-l|≤eps)
    (heu : applyMat A u=l•u) (hev : applyMat A v=k•v) :
    ∃ j : Fin n, |(hA.submatrix i.succAbove).eigenvalues j-l|≤eps := by
  let z := v-(v i/u i)•u
  obtain ⟨hzi,hz⟩ := local_vector_norm i u v hu hv huv hui
  have hzi' : z i=0 := hzi
  have hze : applyMat A z-l•z = (k-l)•v := by
    simp only [z,map_sub,map_smul,heu,hev,smul_sub,smul_smul]
    module
  have hres : ‖applyMat A z-l•z‖≤eps*‖z‖ := by
    rw [hze,norm_smul,Real.norm_eq_abs,hv,mul_one]
    exact hgap.trans (le_mul_of_one_le_right heps hz)
  let B := minor A i
  have hd : ‖delete i z‖=‖z‖ := norm_delete_eq i z hzi'
  have hn : delete i z≠0 := by
    intro hh
    rw [hh,norm_zero] at hd
    linarith
  have hres' : ‖applyMat B (delete i z)-l•delete i z‖≤eps*‖delete i z‖ := by
    rw [delete_mat A i z hzi',← delete_sub_smul,hd]
    exact (norm_delete_le i _).trans hres
  exact approximate_eigen_near (A:=B) (hA.submatrix i.succAbove) (delete i z) hn l eps heps hres'
#print axioms nearby_minor_eigenvalue
end DiagonalGap
