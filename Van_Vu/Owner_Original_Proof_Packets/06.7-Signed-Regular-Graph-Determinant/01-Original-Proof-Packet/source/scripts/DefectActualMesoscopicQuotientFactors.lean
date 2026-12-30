import scripts.DefectActualMesoscopicRemovableGradient
/-! Both inverse factors of the reversal observable are products of
bounded stereographic coordinates, with no quotient singularity. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicGlobalTaylor
namespace Vu.DefectActualMesoscopicQuotientFactors
def T₀(q:ℂ):ℂ:=2*q/(den q:ℂ)
def S₀(q:ℂ):ℝ:=1-(test q).re
def L₀(q x:ℂ):ℂ:=(2*x-T₀ q*Vu.DefectMesoscopicGlobalTaylor.inner q x)/(den q:ℂ)
theorem S_eq(q:ℂ):S₀ q=2/(den q):=by unfold S₀ test;have h:=den_pos q;field_simp [h.ne'];unfold den;ring
theorem actual(q:ℂ):
 h₁ q=star (T₀ q)*(S₀ q:ℂ)*test q ∧ h₂ q=T₀ q*(S₀ q:ℂ)*test q:=by
 rw [S_eq];unfold h₁ h₂ T₀;simp only [star_div₀,star_mul',star_ofNat,Complex.star_def,Complex.conj_ofReal];push_cast;constructor <;> ring
theorem cap(q:ℂ):‖T₀ q‖≤1:=by
 rw [T₀,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos q)]
 apply (div_le_one (den_pos q)).mpr;unfold den;rw [←Complex.sq_norm];nlinarith only [sq_nonneg (‖q‖-1)]
theorem lip(q p:ℂ):‖T₀ q-T₀ p‖≤2*‖q-p‖:=by
 have he:(T₀ q-T₀ p)*((den q:ℂ)*(den p:ℂ))=2*((q-p)-q*p*star (q-p)):=by
   unfold T₀;have hq:((den q:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (den_pos q).ne'
   have hp:((den p:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (den_pos p).ne'
   field_simp [hq,hp];unfold den;push_cast;rw [←Complex.mul_conj,←Complex.mul_conj];ring
 have hh:1+‖q‖*‖p‖≤den q*den p:=by
   unfold den;rw [←Complex.sq_norm,←Complex.sq_norm]
   nlinarith only [sq_nonneg (‖q‖-‖p‖),sq_nonneg ‖q‖,sq_nonneg ‖p‖,mul_nonneg (sq_nonneg ‖q‖) (sq_nonneg ‖p‖)]
 apply le_of_mul_le_mul_right _ (mul_pos (den_pos q) (den_pos p))
 have h:=congrArg norm he
 simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos q),abs_of_pos (den_pos p),Complex.norm_ofNat] at h
 have hz:=norm_sub_le (q-p) (q*p*star (q-p));rw [norm_mul,norm_mul,norm_star] at hz
 nlinarith only [h,hz,mul_le_mul_of_nonneg_right hh (norm_nonneg (q-p))]
theorem multiplied(q:ℂ):T₀ q*(den q:ℂ)=2*q:=by unfold T₀;exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (den_pos q).ne')
theorem exact_error(q x:ℂ):
 (T₀ (q+x)-T₀ q-L₀ q x)*(den q:ℂ)= -T₀ q*(Complex.normSq x:ℂ)-(T₀ (q+x)-T₀ q)*(Vu.DefectMesoscopicGlobalTaylor.inner q x+(Complex.normSq x:ℂ)):=by
 have h:=multiplied (q+x);rw [den_add] at h
 have h₀:=multiplied q;unfold L₀;rw [sub_mul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (den_pos q).ne')]
 linear_combination h-h₀
theorem bound(q x:ℂ):‖T₀ (q+x)-T₀ q-L₀ q x‖≤6*‖x‖^2:=by
 let t:=T₀ (q+x)-T₀ q;let s:=den q;let X:=‖x‖;let Q:=‖q‖
 have hX:0≤X:=norm_nonneg _;have hQ:0≤Q:=norm_nonneg _
 have hsq:(Complex.normSq x:ℝ)=X^2:=(Complex.sq_norm x).symm
 have hden:s=1+Q^2:=by unfold s den Q;rw [Complex.sq_norm]
 have h₁:‖t‖≤2*X:=by simpa only [t,X,add_sub_cancel_left] using lip (q+x) q
 have h₂:‖t‖≤2:=(norm_sub_le _ _).trans (by linarith only [cap (q+x),cap q])
 have h₃:‖-T₀ q‖≤2:=by rw [norm_neg];linarith only [cap q]
 have hin:‖Vu.DefectMesoscopicGlobalTaylor.inner q x‖≤2*Q*X:=by unfold Vu.DefectMesoscopicGlobalTaylor.inner Q X;apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul,norm_star,norm_star];linarith
 have hr:‖(Complex.normSq x:ℂ)‖=X^2:=by simp only [Complex.norm_real,Real.norm_eq_abs,hsq,abs_of_nonneg (sq_nonneg X)]
 have H:‖T₀ (q+x)-T₀ q-L₀ q x‖*s≤2*X^2+2*X*(2*Q*X)+2*X^2:=by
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
#print axioms bound
#print axioms actual
#print axioms lip
#print axioms exact_error
end Vu.DefectActualMesoscopicQuotientFactors
