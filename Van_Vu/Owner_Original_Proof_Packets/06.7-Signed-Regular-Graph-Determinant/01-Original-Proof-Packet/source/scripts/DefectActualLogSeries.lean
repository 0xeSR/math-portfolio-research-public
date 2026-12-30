import scripts.DefectActualSpectralLog
import Vu.DefectLogSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! Actual Hermitian power trace and regular-adjacency eigenvalue bound,
feeding the large fixed imaginary-height logarithm series. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualLogSeries
open Vu.DefectActualSpectralLog Vu.DefectUniformGraphEndpoint Vu.DefectSpectralLogDeriv Vu.DefectLogSeries

theorem hermitian_trace_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace (A^k) = ∑ i, ((hA.eigenvalues i:ℂ)^k) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))
  have hU : star U*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U*star U=1 := unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A=U*D*star U := hA.spectral_theorem
  have hp : ∀ l : ℕ, A^l=U*D^l*star U := by
    intro l
    induction l with
    | zero => simpa using hU'.symm
    | succ l ih =>
      rw [pow_succ, ih, pow_succ]
      conv_lhs => rw [hspec]
      calc
        _ = U*D^l*(star U*U)*D*star U := by noncomm_ring
        _ = _ := by rw [hU, mul_one]; noncomm_ring
  rw [hp, Matrix.trace_mul_cycle, hU, one_mul]
  unfold D
  rw [Matrix.diagonal_pow,Matrix.trace_diagonal]
  rfl

theorem hermitian_re_trace_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) :
    (Matrix.trace (A^k)).re = ∑ i, (hA.eigenvalues i)^k := by
  have H := congrArg Complex.re (hermitian_trace_pow A hA k)
  simpa [Complex.re_sum, ←Complex.ofReal_pow] using H

theorem actualEigenvalue_abs_le_degree {N d : ℕ} (g : RegularGraph N d) (i : Fin N) :
    |actualEigenvalue g i| ≤ (d:ℝ) := by
  classical
  let A : Matrix (Fin N) (Fin N) ℂ := g.val.adjMatrix ℂ
  let hA : A.IsHermitian := shifted_adjacency_hermitian g
  let v : Fin N → ℂ := ⇑(hA.eigenvectorBasis i)
  have hv : A *ᵥ v = (hA.eigenvalues i:ℂ) • v := by
    simpa only [v,RCLike.real_smul_eq_coe_smul (K:=ℂ)] using hA.mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := hA.eigenvectorBasis.orthonormal.ne_zero i
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i:ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.toLin'_apply]
    exact ⟨hv,hv0⟩
  obtain ⟨j,hj⟩ := eigenvalue_mem_ball heig
  have hdiag : A j j=0 := by simp [A,SimpleGraph.adjMatrix_apply]
  have hrows : (∑ k, ‖A j k‖) = (d:ℝ) := by
    simp only [A,SimpleGraph.adjMatrix_apply, apply_ite, norm_one,norm_zero]
    rw [← SimpleGraph.degree_eq_sum_if_adj (R:=ℝ) g.val j, g.property.degree_eq]
  have hle : (∑ k ∈ Finset.univ.erase j, ‖A j k‖) ≤ (d:ℝ) := by
    rw [←hrows]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
  rw [Metric.mem_closedBall,dist_eq_norm,hdiag,sub_zero,Complex.norm_real] at hj
  exact hj.trans hle

theorem actual_trace_power_spectral {N d : ℕ} (g : RegularGraph N d) (k : ℕ) :
    (Matrix.trace (g.val.adjMatrix ℂ ^ k)).re = ∑ i, (actualEigenvalue g i)^k :=
  hermitian_re_trace_pow _ _ k

theorem actual_smoothedLogDet_large_series {N d : ℕ} (g : RegularGraph N d)
    (eta : ℝ) (heta : 0<eta) (hd : (d:ℝ)<eta) :
    smoothedLogDet g eta=(N:ℝ)*Real.log eta+
      ∑' k, ∑ i, logSeriesTerm (actualEigenvalue g i) eta k := by
  rw [actual_smoothedLogDet_spectral g eta heta]
  simpa using finite_logTerm_series (actualEigenvalue g) eta heta
    (fun i => (actualEigenvalue_abs_le_degree g i).trans_lt hd)

#print axioms hermitian_trace_pow
#print axioms hermitian_re_trace_pow
#print axioms actualEigenvalue_abs_le_degree
#print axioms actual_trace_power_spectral
#print axioms actual_smoothedLogDet_large_series
end Vu.DefectActualLogSeries
