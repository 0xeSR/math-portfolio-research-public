import scripts.DefectActualMesoscopicTestBranch
/-! Exact arbitrary-centre Taylor expansion of the stereographic test;
the linear part is additive, the remainder needs only a second moment. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectMesoscopicInversionTest
namespace Vu.DefectMesoscopicGlobalTaylor
def inner(q x:ℂ):ℂ:=q*star x+star q*x
def lin(q x:ℂ):ℂ:=((q-1)*star x+(star q+1)*x-test q*inner q x)/(den q:ℂ)
theorem multiplied(q:ℂ):test q*(den q:ℂ)=(q-1)*(star q+1):=by
 have hz:den q≠0:=(den_pos q).ne'
 apply Complex.ext <;> simp only [test,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
   Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
   Complex.star_def,Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,sub_zero,add_zero]
 all_goals field_simp [hz]
 all_goals try simp only [Complex.normSq_apply]
 all_goals ring
theorem den_add(q x:ℂ):(den (q+x):ℂ)=(den q:ℂ)+inner q x+(Complex.normSq x:ℂ):=by
 unfold den inner;push_cast;rw [←Complex.mul_conj,←Complex.mul_conj,←Complex.mul_conj,map_add];change 1+(q+x)*(star q+star x)=1+q*star q+(q*star x+star q*x)+x*star x;ring
theorem exact_error(q x:ℂ):
 (test (q+x)-test q-lin q x)*(den q:ℂ)=
 (1-test q)*(Complex.normSq x:ℂ)-(test (q+x)-test q)*(inner q x+(Complex.normSq x:ℂ)):=by
 have h:=multiplied (q+x);rw [den_add,star_add] at h
 have e:=multiplied q;have he:x*star x=(Complex.normSq x:ℂ):=Complex.mul_conj x
 have hz:(den q:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (den_pos q).ne'
 unfold lin;rw [sub_mul,div_mul_cancel₀ _ hz];unfold inner at *
 linear_combination h-e+he
theorem bound(q x:ℂ):‖test (q+x)-test q-lin q x‖≤6*‖x‖^2:=by
 let t:=test (q+x)-test q;let s:=den q;let X:=‖x‖;let Q:=‖q‖
 have hX:0≤X:=norm_nonneg _;have hQ:0≤Q:=norm_nonneg _
 have hsq:(Complex.normSq x:ℝ)=X^2:=(Complex.sq_norm x).symm
 have hden:s=1+Q^2:=by unfold s den Q;rw [Complex.sq_norm]
 have h₁:‖t‖≤2*X:=by simpa only [t,X,add_sub_cancel_left] using lipschitz (q+x) q
 have h₂:‖t‖≤2:=(norm_sub_le _ _).trans (by linarith only [cap (q+x),cap q])
 have h₃:‖1-test q‖≤2:=(norm_sub_le _ _).trans (by rw [norm_one];linarith only [cap q])
 have hin:‖inner q x‖≤2*Q*X:=by unfold inner Q X;apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul,norm_star,norm_star];linarith
 have hr:‖(Complex.normSq x:ℂ)‖=X^2:=by simp only [Complex.norm_real,Real.norm_eq_abs,hsq,abs_of_nonneg (sq_nonneg X)]
 have H:‖test (q+x)-test q-lin q x‖*s≤2*X^2+2*X*(2*Q*X)+2*X^2:=by
   have hh:=congrArg norm (exact_error q x);rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos q)] at hh
   apply hh.le.trans;apply (norm_sub_le _ _).trans;rw [norm_mul,norm_mul]
   have hi:=((norm_add_le _ _).trans (add_le_add hin hr.le))
   have ha:=mul_le_mul_of_nonneg_left hi (norm_nonneg t)
   rw [mul_add] at ha
   rw [hr];have hA:=mul_le_mul_of_nonneg_right h₁ (show 0≤2*Q*X by positivity);have hB:=mul_le_mul_of_nonneg_right h₂ (sq_nonneg X)
   have hC:=mul_le_mul_of_nonneg_right h₃ (sq_nonneg X);unfold t at hA hB ha;linarith only [hA,hB,ha,hC]
 have hs:0<s:=den_pos q
 apply (le_of_mul_le_mul_right _ hs)
 change _≤(6*X^2)*s;rw [hden] at *
 nlinarith only [H,mul_nonneg (sq_nonneg X) (sq_nonneg (Q-1)),mul_nonneg (sq_nonneg X) (sq_nonneg Q)]
#print axioms multiplied
#print axioms exact_error
#print axioms bound
end Vu.DefectMesoscopicGlobalTaylor
