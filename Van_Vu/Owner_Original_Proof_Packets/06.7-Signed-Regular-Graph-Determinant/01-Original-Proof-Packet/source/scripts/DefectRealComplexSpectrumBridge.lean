import scripts.DefectActualSpectralLog
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
/-! Exact multiplicity-sensitive real/complex Hermitian adjacency bridge.
No assertion of termwise equality of the two independently chosen
eigenvalue enumerations: all tests and finite counting measures agree by
equality of the root multisets. Permutation-reindexed real enumerations,
including HHW's explicitly sorted real basis, are supported. -/
noncomputable section
open scoped BigOperators Classical Polynomial
open Matrix Polynomial MeasureTheory
open Vu.DefectActualSpectralLog Vu.DefectUniformGraphEndpoint Vu.DefectSpectralLogDeriv
namespace Vu.DefectRealComplexSpectrumBridge
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev liftR : Matrix I I ℝ →+* Matrix I I ℂ:=Complex.ofRealHom.mapMatrix

theorem real_shifted_det (A : Matrix I I ℝ) (hA : A.IsHermitian) (z : ℂ) :
    (liftR A-z • (1:Matrix I I ℂ)).det=∏ i,((hA.eigenvalues i:ℂ)-z) := by
  let U : Matrix I I ℝ:=hA.eigenvectorUnitary
  let E:=liftR (I:=I)
  have hU : star U*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hD : star U*A*U=Matrix.diagonal hA.eigenvalues := hA.star_mul_self_mul_eq_diagonal
  have hI : E (star U)*E U=1 := by rw [←map_mul,hU,map_one]
  have hD' : E (star U)*E A*E U=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ)) := by
    rw [←map_mul,←map_mul,hD]
    ext i j
    change ((Matrix.diagonal hA.eigenvalues i j:ℝ):ℂ)=_
    by_cases hij : i=j <;> simp [hij]
  have hshift : E (star U)*(E A-z • (1:Matrix I I ℂ))*E U=
      Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ)-z) := by
    calc
      _ = E (star U)*E A*E U-z • (E (star U)*E U) := by
        simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul]
      _ = _ := by
        rw [hD',hI]
        ext i j; by_cases hij : i=j <;> simp [hij]
  have hh:=congrArg Matrix.det hshift
  rw [det_mul_right_comm,hI,one_mul,det_diagonal] at hh
  exact hh

def realAdjHermitian {N d : ℕ} (g : RegularGraph N d) : (g.val.adjMatrix ℝ).IsHermitian := by
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose,star_trivial] using g.val.isSymm_adjMatrix (α:=ℝ)
abbrev realEigenvalue {N d : ℕ} (g : RegularGraph N d) := (realAdjHermitian g).eigenvalues
theorem lift_adj {N d : ℕ} (g : RegularGraph N d) : liftR (g.val.adjMatrix ℝ)=g.val.adjMatrix ℂ := by
  ext i j
  change ((g.val.adjMatrix ℝ i j:ℝ):ℂ)=g.val.adjMatrix ℂ i j
  by_cases h : g.val.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,h]
theorem adj_real_shifted_det {N d : ℕ} (g : RegularGraph N d) (z : ℂ) :
    (g.val.adjMatrix ℂ-z • (1:Matrix (Fin N) (Fin N) ℂ)).det =
      ∏ i,((realEigenvalue g i:ℂ)-z) := by
  rw [←lift_adj g]
  exact real_shifted_det _ (realAdjHermitian g) z

theorem permuted_real_smoothedLogDet {N d : ℕ} (g : RegularGraph N d) (π : Equiv.Perm (Fin N))
    (η : ℝ) (hη : 0<η) :
    smoothedLogDet g η=∑ i,logTerm (realEigenvalue g (π i)) η := by
  rw [Equiv.sum_comp π (fun i=>logTerm (realEigenvalue g i) η)]
  unfold smoothedLogDet
  rw [adj_real_shifted_det,norm_prod,Real.log_prod Finset.univ _
    (fun i _=>norm_ne_zero_iff.mpr (shifted_eigenvalue_nonzero _ η hη))]
  apply Finset.sum_congr rfl
  intro i _
  exact log_norm_shifted_eigenvalue _ η hη

def rootList (v : I→ℝ) : Multiset ℝ :=Finset.univ.val.map v
def coordPoly (v : I→ℝ) : Polynomial ℝ:=∏ i,(X-C (v i))
omit [DecidableEq I] in
theorem coordPoly_roots (v : I→ℝ) : (coordPoly v).roots=rootList v := by
  have h:=Polynomial.roots_multiset_prod_X_sub_C (rootList v)
  simpa only [rootList,Multiset.map_map,Function.comp_def,coordPoly,Finset.prod] using h
omit [DecidableEq I] in
theorem flip_prod (v : I→ℝ) (t : ℝ) :
    (∏ i,(t-v i))=(-1:ℝ)^Fintype.card I*(∏ i,(v i-t)) := by
  simp_rw [show ∀ x:ℝ,t-x=(-1)*(x-t) by intro x;ring,Finset.prod_mul_distrib]
  simp

theorem multiplicity_bridge {N d : ℕ} (g : RegularGraph N d) :
    rootList (realEigenvalue g)=rootList (actualEigenvalue g) := by
  have hpoly : coordPoly (realEigenvalue g)=coordPoly (actualEigenvalue g) := by
    apply Polynomial.funext
    intro t
    have he:= (adj_real_shifted_det g (t:ℂ)).symm.trans
      (shifted_det_eq_prod _ (shifted_adjacency_hermitian g) (t:ℂ))
    have hR : (∏ i,(realEigenvalue g i-t))=(∏ i,(actualEigenvalue g i-t)) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_prod,Complex.ofReal_sub] using he
    simp only [coordPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    rw [flip_prod,flip_prod,hR]
  rw [←coordPoly_roots,←coordPoly_roots,hpoly]

theorem test_sum {N d : ℕ} {M : Type*} [AddCommMonoid M] (g : RegularGraph N d)
    (π : Equiv.Perm (Fin N)) (f : ℝ→M) :
    (∑ i,f (realEigenvalue g (π i)))=∑ i,f (actualEigenvalue g i) := by
  rw [Equiv.sum_comp π (fun i=>f (realEigenvalue g i))]
  have h:=congrArg (fun s:Multiset ℝ=>(s.map f).sum) (multiplicity_bridge g)
  simpa only [rootList,Multiset.map_map,Function.comp_def,Finset.sum] using h

theorem counting_measure {N d : ℕ} (g : RegularGraph N d) (π : Equiv.Perm (Fin N))
    (f : ℝ→ℝ) :
    (∑ i,Measure.dirac (f (realEigenvalue g (π i))))=
      ∑ i,Measure.dirac (f (actualEigenvalue g i)) :=
  test_sum g π (fun x=>Measure.dirac (f x))

#print axioms real_shifted_det
#print axioms permuted_real_smoothedLogDet
#print axioms multiplicity_bridge
#print axioms test_sum
#print axioms counting_measure
end Vu.DefectRealComplexSpectrumBridge
