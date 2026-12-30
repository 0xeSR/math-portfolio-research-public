import Vu.DefectChargedPhase
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
open Filter Set
open scoped BigOperators Classical
namespace Vu.DefectSignedVerticalPhase
open Vu.DefectChargedPhase
def pole (x t : ℝ) : ℂ := (x:ℂ)-(t:ℂ)*Complex.I
private theorem pole_re (x t : ℝ) : (pole x t).re=x := by simp [pole,Complex.mul_re]
private theorem pole_im (x t : ℝ) : (pole x t).im= -t := by simp [pole,Complex.mul_im]
private theorem pole_ne (x t : ℝ) (hx:x≠0) : pole x t≠0 := by
 intro hh;apply hx;simpa only [pole_re,Complex.zero_re] using congrArg Complex.re hh
private theorem pole_norm (x t : ℝ) : Complex.normSq (pole x t)=x^2+t^2 := by
 simp [Complex.normSq_apply,pole_re,pole_im,pow_two]
theorem inv_re (x t : ℝ) : (pole x t)⁻¹.re=x/(x^2+t^2) := by rw [Complex.inv_re,pole_re,pole_norm]
theorem inv_im (x t : ℝ) : (pole x t)⁻¹.im=t/(x^2+t^2) := by rw [Complex.inv_im,pole_im,pole_norm,neg_neg]
theorem scalar_diff (x t δ : ℝ) (hd:0<δ) (hx:δ≤|x|) (ht:t∈Icc (0:ℝ) 1) :
 |(pole x t)⁻¹.re-(pole x 1)⁻¹.re|≤δ⁻¹*(pole x 1)⁻¹.im:=by
 rw [inv_re,inv_re,inv_im,one_pow];have hx0:0<x^2:=sq_pos_of_ne_zero ((abs_pos.mp (hd.trans_le hx)))
 have hxt:0<x^2+t^2:=add_pos_of_pos_of_nonneg hx0 (sq_nonneg _)
 have hxo:0<x^2+1:=by positivity
 have ht2:t^2≤1:=by simpa using (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
 have hfrac:x/(x^2+t^2)-x/(x^2+1)=x*(1-t^2)/((x^2+t^2)*(x^2+1)):=by field_simp;ring
 rw [hfrac,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht2),abs_of_pos (mul_pos hxt hxo)]
 have hh:δ*|x|≤x^2:=by calc
   _ ≤ |x| * |x|:=mul_le_mul_of_nonneg_right hx (abs_nonneg _)
   _ = _:=by rw [←sq, sq_abs]
 have hx1:|x| * (1-t^2)≤|x|:=by nlinarith only [mul_nonneg (abs_nonneg x) (sq_nonneg t)]
 rw [show δ⁻¹*(1/(x^2+1))=1/((x^2+1)*δ) by field_simp;ring]
 apply (div_le_div_iff₀ (mul_pos hxt hxo) (mul_pos hxo hd)).mpr
 calc
   _ = (|x| * (1-t^2)*δ)*(x^2+1):=by ring
   _ ≤ (x^2+t^2)*(x^2+1):=by
      apply mul_le_mul_of_nonneg_right _ hxo.le
      exact ((mul_le_mul_of_nonneg_right hx1 hd.le).trans ((mul_comm _ _).le.trans hh)).trans (le_add_of_nonneg_right (sq_nonneg t))
   _ = _:=by ring
variable {ι:Type*}[Fintype ι]
def field (x:ι→ℝ)(t:ℝ):ℂ:=∑i,(pole (x i) t)⁻¹
def product (x:ι→ℝ)(t:ℝ):ℂ:=∏i,pole (x i) t
theorem field_cap(x:ι→ℝ)(δ:ℝ)(hd:0<δ)(hx:∀i,δ≤|x i|)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
 |(field x t).re|≤(1+δ⁻¹)*‖field x 1‖:=by
 have hdiff:|(field x t).re-(field x 1).re|≤δ⁻¹*(field x 1).im:=by
   simp only [field,Complex.re_sum,Complex.im_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
   exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>scalar_diff _ _ _ hd (hx i) ht))
 have hh:=abs_add_le ((field x t).re-(field x 1).re) (field x 1).re
 rw [sub_add_cancel] at hh
 nlinarith only [hh,hdiff,Complex.abs_re_le_norm (field x 1),mul_le_mul_of_nonneg_left (Complex.im_le_norm (field x 1)) (inv_nonneg.mpr hd.le)]
theorem prod_deriv(x:ι→ℝ)(hx:∀i,x i≠0)(t:ℝ):
 HasDerivAt (product x) ((-Complex.I)*field x t*product x t) t:=by
 classical
 have hs(S:Finset ι):HasDerivAt (fun y:ℝ=>∏i∈S,pole (x i) y)
   ((-Complex.I)*(∑i∈S,(pole (x i) t)⁻¹)*(∏i∈S,pole (x i) t)) t:=by
   induction S using Finset.induction_on with
   | empty => simpa using (hasDerivAt_const t (1:ℂ))
   | @insert i S hi ih =>
     have h:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 t:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t))
     have hk:HasDerivAt (pole (x i)) (-Complex.I) t:=by simpa [pole] using (h.mul_const Complex.I).const_sub (x i:ℂ)
     simp only [Finset.prod_insert hi,Finset.sum_insert hi]
     convert hk.mul ih using 1
     field_simp [pole_ne _ _ (hx i)];ring
 exact hs Finset.univ
theorem vertical(x:ι→ℝ)(δ:ℝ)(hd:0<δ)(hx:∀i,δ≤|x i|)(Y:ℝ)(hY:Y∈Icc (0:ℝ) 1):
 ‖unitPhase (product x Y)-unitPhase (product x 0)‖≤(1+δ⁻¹)*‖field x 1‖*Y:=by
 classical
 have hn(i):x i≠0:=abs_pos.mp (hd.trans_le (hx i))
 have hp(t):product x t≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>pole_ne _ _ (hn i))
 let f':=fun t=>Complex.I*((((-Complex.I)*field x t).im:ℝ):ℂ)*unitPhase (product x t)
 have hf(t):HasDerivAt (fun y=>unitPhase (product x y)) (f' t) t:=unitPhase_hasDerivAt _ _ _ (prod_deriv x hn t) (hp t)
 have hh(t:ℝ)(ht:t∈Ico (0:ℝ) 1):‖f' t‖≤(1+δ⁻¹)*‖field x 1‖:=by
   simp only [f',norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,unitPhase_norm (hp _),mul_one]
   simpa only [neg_mul,Complex.neg_im,Complex.I_mul_im,abs_neg] using field_cap x δ hd hx t (Ico_subset_Icc_self ht)
 simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' (fun t _=> (hf t).hasDerivWithinAt) hh Y hY
#print axioms vertical
end Vu.DefectSignedVerticalPhase
