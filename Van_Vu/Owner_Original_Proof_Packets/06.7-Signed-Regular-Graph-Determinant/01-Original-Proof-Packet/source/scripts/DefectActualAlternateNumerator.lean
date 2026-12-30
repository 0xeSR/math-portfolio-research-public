import scripts.DefectActualConditionalSwitchDrift
/-! The nonlinear marked old-bond numerator is exactly a signed-edge
finite determinant difference. Both ratios can be evaluated in the
alternate graph, with no Taylor series for the individual deleted Green
entries. At zero cross block the numerator factors into two *original*
full-edge quadratic numerators, not a product with a small denominator. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualConditionalSwitchDrift Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualAlternateNumerator
variable {V I:Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
def select (f:I→V):Matrix V I ℂ:=fun v i=>if v=f i then 1 else 0
def patch (f:I→V) (C:Matrix I I ℂ):Matrix V V ℂ:=select f*C*(select f).transpose
omit [Fintype I] [DecidableEq I] in
theorem box (f:I→V) (K:Matrix V V ℂ): (select f).transpose*K*select f=K.submatrix f f:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,select,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.submatrix_apply]
theorem ratio (M:Matrix V V ℂ) (f:I→V) (C:Matrix I I ℂ) (hm:M.det≠0):
    (M+patch f C).det/M.det=(1+((M⁻¹).submatrix f f)*C).det:=by
  have hh:=Vu.DefectDeterminantRatio.det_ratio M M⁻¹ (select f*C) (select f).transpose
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)) hm
  rw [←Matrix.mul_assoc _ (select f) C,box] at hh
  exact hh
def signChange:Matrix (Fin 2) (Fin 2) ℂ:=!![0,-2;-2,0]
def q (a b p:ℂ):ℂ:=(1-p)*p+a*b
variable {N d:ℕ}
theorem actual (G:RegularGraph N d) (η:ℝ) (hη:0<η) (e:OrientedEdge G):
    let M:=shifted G η;let f:Fin 2→Fin N:=![e.1,e.2.val]
    (M+patch f signChange).det/M.det=1-4*cavityNumerator G η e:=by
  intro M f
  rw [ratio _ _ _ (shifted_det_nonzero G η hη),Matrix.det_fin_two]
  have hs:=shifted_inverse_symmetric G η e.2.val e.1
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_two,Matrix.one_apply,
    signChange,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const,
    zero_mul,one_mul,mul_zero,mul_one,ite_true,Fin.zero_ne_one,show (1:Fin 2)≠0 from by decide,if_false,zero_add,add_zero]
  change _=1-4*((1-M⁻¹ (f 0) (f 1))*M⁻¹ (f 0) (f 1)+M⁻¹ (f 0) (f 0)*M⁻¹ (f 1) (f 1))
  change M⁻¹ (f 1) (f 0)=M⁻¹ (f 0) (f 1) at hs
  rw [hs];dsimp only [M];ring
theorem relative (G A:RegularGraph N d) (η:ℝ) (hη:0<η) (e:OrientedEdge G):
    let M:=shifted G η;let V:=shifted A η;let f:Fin 2→Fin N:=![e.1,e.2.val]
    4*(M.det/V.det)*cavityNumerator G η e=M.det/V.det-(M+patch f signChange).det/V.det:=by
  intro M V f
  have hh:=actual G η hη e
  change (M+patch f signChange).det/M.det=_ at hh
  have hM:=shifted_det_nonzero G η hη;have hV:=shifted_det_nonzero A η hη
  have hr: (M+patch f signChange).det=(1-4*cavityNumerator G η e)*M.det:=(div_eq_iff (show M.det≠0 from hM)).mp hh
  rw [hr];ring
#print axioms box
#print axioms ratio
#print axioms actual
#print axioms relative
end Vu.DefectActualAlternateNumerator
