import scripts.DefectUniformGraphEndpoint
import Vu.DefectSpectralLogDeriv
import Vu.DefectMicroscopicGap
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Actual adjacency shifted determinant = finite spectral logarithm

Use Mathlib's Hermitian unitary diagonalization, not abstract supplied
eigenvalues, to connect the model's full complex adjacency determinant
and resolvent trace to the already checked finite spectral derivatives.
-/

noncomputable section
open scoped BigOperators Classical Topology
open Matrix Filter
namespace Vu.DefectActualSpectralLog
open Vu.DefectUniformGraphEndpoint Vu.DefectSpectralLogDeriv

theorem shifted_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z : ℂ) :
    (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (A-z • (1:Matrix n n ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ) =
      Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)-z) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU : star U*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hD : star U*A*U=Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)) := by
    exact hA.star_mul_self_mul_eq_diagonal
  change star U*(A-z • (1:Matrix n n ℂ))*U=_
  calc
    _ = star U*A*U-z • (star U*U) := by
      simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    _ = Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))-z • (1:Matrix n n ℂ) := by
      rw [hU,hD]
    _ = _ := by
      ext i j
      by_cases h:i=j <;> simp [h]

theorem shifted_det_eq_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (z : ℂ) :
    (A-z • (1:Matrix n n ℂ)).det = ∏ i, ((hA.eigenvalues i:ℂ)-z) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU : star U*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have H := congrArg Matrix.det (shifted_diagonalization A hA z)
  change (star U*(A-z • (1:Matrix n n ℂ))*U).det = _ at H
  rw [det_mul_right_comm, hU,one_mul,det_diagonal] at H
  exact H

theorem shifted_eigenvalue_nonzero (x eta : ℝ) (heta : 0<eta) :
    (x:ℂ)-(eta:ℂ)*Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp [Complex.mul_im] at hh
  linarith

theorem log_norm_shifted_eigenvalue (x eta : ℝ) (_heta : 0<eta) :
    Real.log ‖(x:ℂ)-(eta:ℂ)*Complex.I‖ = logTerm x eta := by
  have hsq : ‖(x:ℂ)-(eta:ℂ)*Complex.I‖^2=x^2+eta^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  unfold logTerm
  rw [← hsq, Real.log_pow]
  ring

theorem shifted_logdet_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (eta : ℝ) (heta : 0<eta) :
    Real.log ‖(A-((eta:ℂ)*Complex.I) • (1:Matrix n n ℂ)).det‖ =
      ∑ i, logTerm (hA.eigenvalues i) eta := by
  rw [shifted_det_eq_prod A hA, norm_prod, Real.log_prod Finset.univ _
    (fun i _ => norm_ne_zero_iff.mpr (shifted_eigenvalue_nonzero _ eta heta))]
  apply Finset.sum_congr rfl
  intro i _
  exact log_norm_shifted_eigenvalue _ eta heta

theorem shifted_adjacency_hermitian {N d : ℕ} (g : RegularGraph N d) :
    (g.val.adjMatrix ℂ).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply]
  rw [g.val.adj_comm j i]
  split_ifs <;> simp

def actualEigenvalue {N d : ℕ} (g : RegularGraph N d) (i : Fin N) : ℝ :=
  (shifted_adjacency_hermitian g).eigenvalues i

theorem actual_smoothedLogDet_spectral {N d : ℕ} (g : RegularGraph N d)
    (eta : ℝ) (heta : 0<eta) :
    smoothedLogDet g eta=∑ i, logTerm (actualEigenvalue g i) eta :=
  shifted_logdet_spectral _ (shifted_adjacency_hermitian g) eta heta

/-- Actual shifted inverse diagonalization, including nonzero determinant
of the imaginary shift following directly from its real eigenvalues. -/
theorem shifted_inverse_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (eta : ℝ) (heta : 0<eta) :
    (A-((eta:ℂ)*Complex.I) • (1:Matrix n n ℂ))⁻¹ =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((hA.eigenvalues i:ℂ)-(eta:ℂ)*Complex.I)⁻¹) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let B : Matrix n n ℂ := A-((eta:ℂ)*Complex.I) • (1:Matrix n n ℂ)
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)-(eta:ℂ)*Complex.I)
  let Di : Matrix n n ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i:ℂ)-(eta:ℂ)*Complex.I)⁻¹)
  have hU : star U*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U*star U=1 := unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hD : star U*B*U=D := shifted_diagonalization A hA _
  have hB : B=U*D*star U := by
    rw [← hD]
    calc
      _ = (U*star U)*B*(U*star U) := by rw [hU', one_mul, mul_one]
      _ = _ := by noncomm_ring
  have hDi : D*Di=1 := by
    unfold D Di
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j
      simp [shifted_eigenvalue_nonzero _ eta heta]
    · simp [h]
  have hInv : B⁻¹=U*Di*star U := by
    apply Matrix.inv_eq_right_inv
    rw [hB]
    calc
      _ = U*D*(star U*U)*Di*star U := by noncomm_ring
      _ = U*(D*Di)*star U := by rw [hU, mul_one, Matrix.mul_assoc U D Di]
      _ = _ := by rw [hDi, mul_one, hU']
  exact hInv

theorem shifted_inverse_spectral_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (eta : ℝ) (heta : 0<eta) :
    Matrix.trace ((A-((eta:ℂ)*Complex.I) • (1:Matrix n n ℂ))⁻¹) =
      ∑ i, (((hA.eigenvalues i:ℂ)-(eta:ℂ)*Complex.I)⁻¹) := by
  rw [shifted_inverse_diagonalization A hA eta heta, Matrix.trace_mul_cycle,
    unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]

/-- Deterministic inverse entry bound for every actual Hermitian matrix,
via unitary row norms and Cauchy--Schwarz. -/
theorem shifted_inverse_entry_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (eta : ℝ) (heta : 0<eta) (i j : n) :
    ‖((A-((eta:ℂ)*Complex.I) • (1:Matrix n n ℂ))⁻¹) i j‖ ≤ 1/eta := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let f : n → ℂ := fun k => ((hA.eigenvalues k:ℂ)-(eta:ℂ)*Complex.I)⁻¹
  have hU : U*star U=1 := unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hrow (a : n) : (∑ k, ‖U a k‖^2)=1 := by
    have H := congrArg (fun M : Matrix n n ℂ => (M a a).re) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_sum, ← Complex.ofReal_pow] using H
  have hf (k : n) : ‖f k‖≤1/eta := by
    have hsq : ‖(hA.eigenvalues k:ℂ)-(eta:ℂ)*Complex.I‖^2 =
        (hA.eigenvalues k)^2+eta^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
    have hnorm : eta≤‖(hA.eigenvalues k:ℂ)-(eta:ℂ)*Complex.I‖ :=
      (sq_le_sq₀ heta.le (norm_nonneg _)).1 (by rw [hsq]; nlinarith [sq_nonneg (hA.eigenvalues k)])
    unfold f
    rw [norm_inv,one_div]
    exact (inv_le_inv₀ (heta.trans_le hnorm) heta).2 hnorm
  have hcs : (∑ k, ‖U i k‖*‖U j k‖)≤1 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ)≤1)
    have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun k => ‖U i k‖) (fun k => ‖U j k‖)
    simpa [hrow i,hrow j] using H
  rw [shifted_inverse_diagonalization A hA eta heta]
  change ‖(U*Matrix.diagonal f*star U) i j‖≤_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,norm_star]
  calc
    _ ≤ ∑ k, ‖U i k*f k*star (U j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, (1/eta)*(‖U i k‖*‖U j k‖) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul,norm_mul,norm_star]
      calc
        _ = ‖f k‖*(‖U i k‖*‖U j k‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hf k)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (1/eta)*(∑ k, ‖U i k‖*‖U j k‖) := by rw [Finset.mul_sum]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hcs (one_div_nonneg.mpr heta.le)

#print axioms shifted_inverse_entry_bound

theorem actual_smoothedLogDet_deriv {N d : ℕ} (g : RegularGraph N d)
    (eta : ℝ) (heta : 0<eta) :
    HasDerivAt (smoothedLogDet g)
      (Matrix.trace ((g.val.adjMatrix ℂ-((eta:ℂ)*Complex.I) •
        (1:Matrix (Fin N) (Fin N) ℂ))⁻¹)).im eta := by
  have H := sum_log_resolvent_deriv (Finset.univ : Finset (Fin N))
    (actualEigenvalue g) eta heta
  have H' : HasDerivAt (smoothedLogDet g)
      (∑ i : Fin N, (((actualEigenvalue g i:ℂ)-(eta:ℂ)*Complex.I)⁻¹).im) eta :=
    H.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds heta] with y hy
      exact actual_smoothedLogDet_spectral g y hy)
  rw [shifted_inverse_spectral_trace _ (shifted_adjacency_hermitian g) eta heta,
    Complex.im_sum]
  exact H'

/-- The real and complex adjacency determinants are precisely related by
the real embedding, including singular matrices. -/
theorem actual_det_cast {N d : ℕ} (g : RegularGraph N d) :
    (g.val.adjMatrix ℂ).det=(detReal g:ℂ) := by
  classical
  have hm : (g.val.adjMatrix ℝ).map Complex.ofRealHom=g.val.adjMatrix ℂ := by
    ext i j
    simp only [Matrix.map_apply,SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [← hm]
  exact (Complex.ofRealHom.map_det (g.val.adjMatrix ℝ)).symm

theorem actual_det_eq_prod {N d : ℕ} (g : RegularGraph N d) :
    detReal g=∏ i, actualEigenvalue g i := by
  apply Complex.ofReal_injective
  rw [← actual_det_cast g, (shifted_adjacency_hermitian g).det_eq_prod_eigenvalues]
  push_cast
  rfl

theorem actual_logDetReal_spectral {N d : ℕ} (g : RegularGraph N d) (hd : detReal g≠0) :
    logDetReal g=∑ i, Real.log |actualEigenvalue g i| := by
  have hx : ∀ i, actualEigenvalue g i≠0 := by
    intro i hi
    apply hd
    rw [actual_det_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [logDetReal,actual_det_eq_prod,Finset.abs_prod,
    Real.log_prod Finset.univ _ (fun i _ => abs_ne_zero.mpr (hx i))]

theorem logTerm_sub_logAbs_gap (x eta : ℝ) (hx : x≠0) :
    logTerm x eta-Real.log |x|=Vu.DefectMicroscopicGap.gapTerm x eta := by
  have hxs : x^2≠0 := pow_ne_zero 2 hx
  have hsum : x^2+eta^2≠0 := ne_of_gt (add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero hx) (sq_nonneg eta))
  have hlogx : Real.log (x^2)=2*Real.log |x| := by
    rw [← sq_abs x,Real.log_pow]
    norm_num
  unfold logTerm Vu.DefectMicroscopicGap.gapTerm
  rw [div_pow,show 1+eta^2/x^2=(x^2+eta^2)/x^2 by field_simp [hxs],
    Real.log_div hsum hxs,hlogx]
  ring

/-- Exact real-to-microscopic positive-gap comparison on the actual
adjacency spectrum, in arbitrary positive level scaling c. -/
theorem actual_micro_gap_identity {N d : ℕ} (g : RegularGraph N d)
    (c Y : ℝ) (hc : 0<c) (hY : 0<Y) (hd : detReal g≠0) :
    smoothedLogDet g (Y/c)-logDetReal g=
      ∑ i, Vu.DefectMicroscopicGap.gapTerm (c*actualEigenvalue g i) Y := by
  have hx : ∀ i, actualEigenvalue g i≠0 := by
    intro i hi
    apply hd
    rw [actual_det_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [actual_smoothedLogDet_spectral _ _ (div_pos hY hc),
    actual_logDetReal_spectral _ hd,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [logTerm_sub_logAbs_gap _ _ (hx i)]
  unfold Vu.DefectMicroscopicGap.gapTerm
  rw [div_div]

theorem actual_micro_gap_bound {N d : ℕ} (g : RegularGraph N d)
    (c Y δ : ℝ) (hc : 0<c) (hY : 0<Y) (hδ : 0<δ)
    (hgap : ∀ i, δ≤|c*actualEigenvalue g i|) :
    0≤smoothedLogDet g (Y/c)-logDetReal g ∧
    smoothedLogDet g (Y/c)-logDetReal g ≤
      (Y^2*(1+1/δ^2)/2)*(∑ i,1/(1+(c*actualEigenvalue g i)^2)) := by
  have hd : detReal g≠0 := by
    rw [actual_det_eq_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    have H := hgap i
    rw [hi,mul_zero,abs_zero] at H
    linarith
  rw [actual_micro_gap_identity g c Y hc hY hd]
  exact Vu.DefectMicroscopicGap.finite_gap_sum_bound
    (fun i => c*actualEigenvalue g i) Y δ hδ hgap

/-- The Sine-scale scalar trace cap in the gap bound is the actual
unscaled adjacency resolvent, normalized by the same scale c. -/
theorem actual_micro_cap_trace {N d : ℕ} (g : RegularGraph N d)
    (c : ℝ) (hc : 0<c) :
    (∑ i,1/(1+(c*actualEigenvalue g i)^2)) =
      (1/c)*(Matrix.trace
      ((g.val.adjMatrix ℂ-(((1/c:ℝ):ℂ)*Complex.I) •
        (1:Matrix (Fin N) (Fin N) ℂ))⁻¹)).im := by
  rw [shifted_inverse_spectral_trace _ (shifted_adjacency_hermitian g) _ (one_div_pos.mpr hc),
    Complex.im_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [imaginary_resolvent_term]
  change 1/(1+(c*actualEigenvalue g i)^2) =
    (1/c)*((1/c)/((actualEigenvalue g i)^2+(1/c)^2))
  have h1 : 1+(c*actualEigenvalue g i)^2≠0 := by positivity
  have h2 : (actualEigenvalue g i)^2+(1/c)^2≠0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (one_div_pos.mpr hc)))
  field_simp [ne_of_gt hc,h1,h2]
  ring

#print axioms actual_det_eq_prod
#print axioms actual_logDetReal_spectral
#print axioms actual_micro_gap_bound
#print axioms actual_micro_cap_trace

#print axioms shifted_det_eq_prod
#print axioms shifted_logdet_spectral
#print axioms actual_smoothedLogDet_spectral
#print axioms shifted_inverse_spectral_trace
#print axioms actual_smoothedLogDet_deriv

end Vu.DefectActualSpectralLog
