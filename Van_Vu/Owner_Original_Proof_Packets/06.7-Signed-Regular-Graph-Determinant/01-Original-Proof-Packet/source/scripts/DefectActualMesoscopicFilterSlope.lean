import scripts.DefectActualMesoscopicFilteredExpansion
import scripts.DefectActualMesoscopicRatioDerivative
/-! Exact pure-imaginary slope of the residual filter, allowing the
same *proved* real-axis Ward event to handle the differentiated
multiplier. No Cauchy estimate at unproved off-axis points is used. -/
noncomputable section
open Polynomial GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.External.RegularSpectralData
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicPolynomialFilter Vu.DefectActualMesoscopicLocalPolynomial
open Vu.DefectActualMesoscopicFilteredExpansion
namespace Vu.DefectActualMesoscopicFilterSlope
def u(l η:ℝ):ℝ:=2*η/(l^2*b l η)
def f(x η:ℝ):ℂ:=(x:ℂ)-(η:ℂ)*Complex.I
def v(M:ℕ)(l x η:ℝ):ℂ:=Complex.I*(f x η)⁻¹-(M:ℂ)*(u l η:ℂ)
theorem den(l η:ℝ):HasDerivAt (b l) (2*η/l^2) η:=by
 change HasDerivAt (fun t:ℝ=>1+t^2/l^2) _ η
 simpa using (((hasDerivAt_id η).pow 2).div_const (l^2)).const_add 1
theorem scaled_den(l x η:ℝ):HasDerivAt (fun t=>(a l t).eval x) (-u l η*(a l η).eval x) η:=by
 have he(t:ℝ):(a l t).eval x=(b l t)⁻¹*(1-(l^2)⁻¹*x^2):=by simp [a]
 simp_rw [he]
 convert ((den l η).inv (bpos l η).ne').mul_const (1-(l^2)⁻¹*x^2) using 1;unfold u;ring
theorem powlog {K:Type*}[NontriviallyNormedField K][NormedAlgebra ℝ K] (g:ℝ→K)(c:K)(η:ℝ)(h:HasDerivAt g (c*g η) η)(M:ℕ):
 HasDerivAt (fun t=>g t^M) ((M:K)*c*g η^M) η:=by
 induction M with
 | zero=>simpa using (hasDerivAt_const η (1:K))
 | succ n ih=>
   simp only [pow_succ];convert ih.mul h using 1;push_cast;ring
theorem actual(M:ℕ)(l x η:ℝ)(hl:0<l)(hη:0<η):
 HasDerivAt (fun t=>Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 t) x)
  (Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 η) x*v M l x η) η:=by
 have hr:=powlog (fun t=>(a l t).eval x) (-u l η) η (scaled_den l x η) M
 have hr':HasDerivAt (fun t=>(((a l t).eval x:ℝ):ℂ)^M) (((M:ℝ)*(-u l η)*(a l η).eval x^M:ℝ):ℂ) η:=by
   simpa using hr.ofReal_comp
 have hf:=Vu.DefectActualMesoscopicRatioDerivative.factor x η
 have hne:f x η≠0:=by intro hz;have h:=congrArg Complex.im hz;simp [f] at h;linarith
 change HasDerivAt (f x) (-Complex.I) η at hf
 have he(t:ℝ):Vu.DefectActualMesoscopicPolynomialFilter.residual M l (spectralParameter 0 t) x=(((a l t).eval x:ℝ):ℂ)^M/f x t:=by
   unfold Vu.DefectActualMesoscopicPolynomialFilter.residual;rw [eval_ratio l t x hl];simp only [spectralParameter,Complex.ofReal_zero,zero_add,f]
 simp_rw [he];convert hr'.div hf hne using 1;unfold v;push_cast;field_simp [hne];ring
theorem fcap(x η:ℝ)(hη:0<η):η≤‖f x η‖:=by
 simpa only [f,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.ofReal_re,mul_one,zero_mul,add_zero,zero_sub,abs_neg,abs_of_pos hη] using Complex.abs_im_le_norm (f x η)
theorem scaled(M:ℕ)(l x η:ℝ)(hl:1≤l)(hη:0<η)(hM:(M:ℝ)*η^2≤1):
 η*‖v M l x η‖≤3:=by
 have hl':0<l:=zero_lt_one.trans_le hl
 have hb:1≤b l η:=by unfold b;exact le_add_of_nonneg_right (by positivity)
 have hd:1≤l^2*b l η:=(one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hb)
 have hu:0≤u l η:=by unfold u;exact div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (bpos l η).le)
 have hu':u l η≤2*η:=by unfold u;exact div_le_self (by positivity) hd
 have h1:η*‖(f x η)⁻¹‖≤1:=by rw [norm_inv,←div_eq_mul_inv];exact (div_le_one (hη.trans_le (fcap x η hη))).mpr (fcap x η hη)
 have he:=norm_sub_le (Complex.I*(f x η)⁻¹) ((M:ℂ)*(u l η:ℂ))
 simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu] at he
 apply (mul_le_mul_of_nonneg_left he hη.le).trans
 have hp:=mul_le_mul_of_nonneg_left hu' (mul_nonneg hη.le (Nat.cast_nonneg M))
 nlinarith only [h1,hM,hp]
#print axioms actual
#print axioms scaled
end Vu.DefectActualMesoscopicFilterSlope
