import scripts.DefectActualConditionalSwitchDrift
/-! Globally bounded, antisymmetric-under-inversion degree-two rational
test. Stereographic projection makes the exact Lipschitz constant two,
and its linearization about the neutral determinant is globally quadratic. -/
noncomputable section
open scoped ComplexConjugate
namespace Vu.DefectMesoscopicInversionTest
def den (w:ℂ):ℝ:=1+Complex.normSq w
def test (w:ℂ):ℂ:=⟨(Complex.normSq w-1)/den w,2*w.im/den w⟩
def coord (w:ℂ):ℝ:=2*w.re/den w
theorem den_pos (w:ℂ):0<den w:=by unfold den;linarith [Complex.normSq_nonneg w]
theorem sphere (w:ℂ):‖test w‖^2+coord w^2=1:=by
  have hw:den w≠0:=(den_pos w).ne'
  rw [Complex.sq_norm];simp only [test,Complex.normSq_apply,coord]
  field_simp [hw];unfold den;rw [Complex.normSq_apply];ring
theorem cap (w:ℂ):‖test w‖≤1:=by nlinarith only [sphere w,sq_nonneg (coord w),norm_nonneg (test w)]
theorem inv (w:ℂ) (hw:w≠0):test w⁻¹= -test w:=by
  have h:Complex.normSq w≠0:=(Complex.normSq_pos.mpr hw).ne'
  have hd:=den_pos w;unfold den at hd
  have he:1+(Complex.normSq w)⁻¹=(1+Complex.normSq w)/Complex.normSq w:=by field_simp [h];ring
  apply Complex.ext <;> simp only [test,Complex.neg_re,Complex.neg_im,den,Complex.normSq_inv,Complex.inv_im,he,div_div_eq_mul_div]
  all_goals field_simp [h,hd.ne'] <;> ring
theorem distance (w z:ℂ):
    (‖test w-test z‖^2+(coord w-coord z)^2)*(den w*den z)=4*‖w-z‖^2:=by
  have hw:den w≠0:=(den_pos w).ne'
  have hz:den z≠0:=(den_pos z).ne'
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,test,coord]
  field_simp [hw,hz];unfold den;simp only [Complex.normSq_apply];ring
theorem lipschitz (w z:ℂ):‖test w-test z‖≤2*‖w-z‖:=by
  have hd:1≤den w*den z:=by
    have h(x:ℂ):1≤den x:=by unfold den;linarith [Complex.normSq_nonneg x]
    simpa using mul_le_mul (h w) (h z) zero_le_one (den_pos w).le
  have h:=mul_le_mul_of_nonneg_left hd (add_nonneg (sq_nonneg ‖test w-test z‖) (sq_nonneg (coord w-coord z)))
  rw [mul_one,distance] at h
  nlinarith only [h,sq_nonneg (coord w-coord z),norm_nonneg (w-z),norm_nonneg (test w-test z)]
theorem exact_linear (w:ℂ):test w=(w-1)-(star w/(den w:ℂ))*(w-1)^2:=by
  have hw:den w≠0:=(den_pos w).ne'
  apply mul_right_cancel₀ (show (den w:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hw)
  rw [sub_mul];simp only [div_eq_mul_inv]
  have he:(star w*(den w:ℂ)⁻¹*(w-1)^2)*(den w:ℂ)=star w*(w-1)^2:=by
    calc
      _=(star w*(w-1)^2)*((den w:ℂ)⁻¹*(den w:ℂ)):=by ring
      _=_:=by rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw),mul_one]
  rw [he]
  apply Complex.ext <;> simp only [test,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,pow_two,mul_zero,mul_one,sub_zero,add_zero]
  all_goals (field_simp [hw]; unfold den; simp only [Complex.normSq_apply]; ring)
theorem remainder (w:ℂ):‖test w-(w-1)‖≤‖w-1‖^2/2:=by
  rw [exact_linear];simp only [sub_sub_cancel_left,norm_neg,norm_mul,norm_div,norm_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos w)]
  have hc:‖w‖/den w≤1/2:=by
    apply (div_le_iff₀ (den_pos w)).mpr
    unfold den;rw [←Complex.sq_norm];nlinarith only [sq_nonneg (‖w‖-1)]
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖w-1‖)]
theorem near (w:ℂ) (hw:‖w-1‖≤1):‖w-1‖≤2*‖test w‖:=by
  have h:=norm_sub_le (test w) (test w-(w-1));rw [sub_sub_cancel] at h
  have he:=remainder w
  nlinarith only [h,he,mul_le_mul_of_nonneg_left hw (norm_nonneg (w-1))]
#print axioms sphere
#print axioms cap
#print axioms inv
#print axioms lipschitz
#print axioms remainder
#print axioms near
end Vu.DefectMesoscopicInversionTest
