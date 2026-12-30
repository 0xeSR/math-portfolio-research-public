import scripts.DefectActualMesoscopicConditionalBias
/-! Uniform crucial weighted second-tester derivative estimate without
a symbolic rational Hessian. The global second-order estimate plus
quadratic vanishing at zero imply the factor |q| needed to pair with
the two removable inverse factors. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectMesoscopicGlobalTaylor Vu.DefectActualMesoscopicRemovableTaylor
namespace Vu.DefectActualMesoscopicRemovableGradient
def dg (q x:ℂ):ℂ:=tangent (test q) (lin q x)
theorem quad_cap(q:ℂ):‖g q‖≤4*‖q‖^2:=by
 rw [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bounds q).1]
 apply (mul_le_mul_of_nonneg_left (cap q) (bounds q).1).trans;rw [mul_one]
 unfold m;rw [Complex.sq_norm]
 have hb:1≤den q:=le_add_of_nonneg_right (Complex.normSq_nonneg q)
 exact div_le_self (mul_nonneg (by norm_num) (Complex.normSq_nonneg q)) (one_le_pow₀ hb)
theorem rlin(q x:ℂ)(r:ℝ):dg q ((r:ℂ)*x)=(r:ℂ)*dg q x:=by
 have he:lin q ((r:ℂ)*x)=(r:ℂ)*lin q x:=by unfold lin Vu.DefectMesoscopicGlobalTaylor.inner;simp only [star_mul',Complex.star_def,Complex.conj_ofReal];ring
 unfold dg;rw [he];unfold tangent
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];push_cast;ring
theorem cap_nonzero(q x:ℂ)(hq:q≠0)(hx:x≠0):‖dg q x‖≤50*‖q‖*‖x‖:=by
 let r:ℝ:=‖q‖/‖x‖
 have hp:0<r:=div_pos (norm_pos_iff.mpr hq) (norm_pos_iff.mpr hx)
 have hnorm:‖(r:ℂ)*x‖=‖q‖:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp];exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
 have ht:=Vu.DefectActualMesoscopicRemovableTaylor.actual q ((r:ℂ)*x)
 change ‖g (q+(r:ℂ)*x)-g q-dg q ((r:ℂ)*x)‖≤_ at ht
 rw [hnorm] at ht
 have hu:‖q+(r:ℂ)*x‖≤2*‖q‖:=(norm_add_le _ _).trans (by rw [hnorm];linarith)
 have h₀:‖g (q+(r:ℂ)*x)‖≤16*‖q‖^2:=by
   have h:=quad_cap (q+(r:ℂ)*x);nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) hu 2]
 have hz:dg q ((r:ℂ)*x)=g (q+(r:ℂ)*x)-g q-(g (q+(r:ℂ)*x)-g q-dg q ((r:ℂ)*x)):=by ring
 have h1:‖dg q ((r:ℂ)*x)‖≤50*‖q‖^2:=by
   conv_lhs=>rw [hz]
   apply (norm_sub_le _ _).trans
   linarith only [norm_sub_le (g (q+(r:ℂ)*x)) (g q),h₀,quad_cap q,ht]
 rw [rlin,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h1
 have he:r*‖x‖=‖q‖:=div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
 apply (le_of_mul_le_mul_left _ hp)
 calc
   _≤50*‖q‖^2:=h1
   _=r*(50*‖q‖*‖x‖):=by linear_combination -(50*‖q‖)*he
theorem quotient(q x:ℂ):
 ‖dg q x‖*‖h₁ q‖≤50*‖x‖*‖g q‖ ∧ ‖dg q x‖*‖h₂ q‖≤50*‖x‖*‖g q‖:=by
 by_cases hq:q=0
 · subst q;simp [h₁,h₂,g,m]
 by_cases hx:x=0
 · subst x;simp [dg,tangent,lin,Vu.DefectMesoscopicGlobalTaylor.inner]
 have he:=products q
 have h₁':‖q‖*‖h₁ q‖=‖g q‖:=by rw [←norm_mul,he.1]
 have h₂':‖q‖*‖h₂ q‖=‖g q‖:=by convert congrArg norm he.2 using 1;rw [norm_mul,norm_star]
 constructor
 · apply (mul_le_mul_of_nonneg_right (cap_nonzero q x hq hx) (norm_nonneg _)).trans_eq;linear_combination (50*‖x‖)*h₁'
 · apply (mul_le_mul_of_nonneg_right (cap_nonzero q x hq hx) (norm_nonneg _)).trans_eq;linear_combination (50*‖x‖)*h₂'
#print axioms quad_cap
#print axioms quotient
end Vu.DefectActualMesoscopicRemovableGradient
