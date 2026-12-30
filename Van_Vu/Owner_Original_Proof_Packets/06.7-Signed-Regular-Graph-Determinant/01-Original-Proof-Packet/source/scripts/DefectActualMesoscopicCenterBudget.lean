import scripts.DefectActualMesoscopicMeanSlope
import scripts.DefectActualMesoscopicScalarResponse
/-! Physical center and slope coefficients all grow polynomially only
in the graph scalar; the actual capped scalar moments then suffice. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectActualMesoscopicMeanSlope Vu.DefectActualMesoscopicScalarResponse
open Vu.DefectActualMesoscopicCompression Vu.DefectActualWeightedCross
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualMesoscopicZeroBranch
open Vu.DefectActualMesoscopicRemovableGradient Vu.DefectActualMesoscopicRemovableTest
namespace Vu.DefectActualMesoscopicCenterBudget
variable {N d:ℕ}
def M(w:ℂ):ℝ:=6*(1+‖w‖)
theorem ccap(hd:1≤d){η:ℝ}(hη:0≤η)(hη₁:η≤1):‖c d η‖≤2:=by
 unfold c;rw [norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hη,Complex.norm_I,mul_one,Complex.norm_natCast]
 apply (div_le_self (by positivity) (by exact_mod_cast hd)).trans;linarith only [hη₁]
theorem center(hN:0<N)(hd:3≤d){η:ℝ}(hη:0≤η)(hη₁:η≤1)(w:ℂ):
 ‖A N d η w‖≤M w ∧‖J N d η w‖≤M w ∧‖slope N d η w‖≤8*M w ∧‖curv d η‖≤8:=by
 have hN':1≤(N:ℝ):=by exact_mod_cast hN
 have hR:‖R0 (N:=N) (d:=d) η‖≤1:=(Rcap η (by omega:1≤d)).trans ((div_le_one (Nat.cast_pos.mpr hN)).mpr hN')
 have hD:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
 have hca:=ccap (by omega:1≤d) hη hη₁
 have hab:‖A N d η w‖≤M w:=by
   unfold A;apply (norm_add_le _ _).trans;apply (add_le_add_right (norm_sub_le _ _) _).trans
   simp only [norm_mul,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_natCast]
   have h:=norm_add_le (1:ℂ) (((η:ℂ)*Complex.I)*w)
   simp only [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hη] at h
   have hh:=div_le_self (norm_nonneg (1+(η:ℂ)*Complex.I*w)) hD
   unfold M;nlinarith only [hR,h,hh,mul_le_mul_of_nonneg_right hη₁ (norm_nonneg w),norm_nonneg w]
 have hj:‖J N d η w‖≤M w:=by unfold J M;rw [norm_mul,Complex.norm_ofNat];linarith only [norm_sub_le w (R0 (N:=N) (d:=d) η),hR,norm_nonneg w]
 refine ⟨hab,hj,?_,?_⟩
 · unfold Vu.DefectActualMesoscopicScalarResponse.slope;apply (norm_sub_le _ _).trans;simp only [norm_mul,Complex.norm_ofNat]
   have h:=mul_le_mul (mul_le_mul_of_nonneg_left hab (show 0≤(2:ℝ) by norm_num)) hca (norm_nonneg _) (by unfold M;positivity)
   nlinarith only [h,hj]
 · unfold curv;apply (norm_sub_le _ _).trans;rw [norm_pow,Complex.norm_ofNat]
   nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hca 2]
theorem dgcap(q x:ℂ):‖dg q x‖≤36*‖x‖:=by
 by_cases hx:x=0
 · subst x;simp [dg,Vu.DefectActualMesoscopicRemovableTaylor.tangent,Vu.DefectMesoscopicGlobalTaylor.lin,Vu.DefectMesoscopicGlobalTaylor.inner]
 let r:ℝ:=1/‖x‖
 have hr:0<r:=one_div_pos.mpr (norm_pos_iff.mpr hx)
 have hid:r*‖x‖=1:=one_div_mul_cancel (norm_ne_zero_iff.mpr hx)
 have hn:‖(r:ℂ)*x‖=1:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hid]
 have h:=Vu.DefectActualMesoscopicRemovableTaylor.actual q ((r:ℂ)*x)
 change ‖g (q+(r:ℂ)*x)-g q-dg q ((r:ℂ)*x)‖≤_ at h
 have hl:=Vu.DefectActualMesoscopicQuadraticBias.lip (q+(r:ℂ)*x) q;rw [add_sub_cancel_left,hn] at hl;rw [hn] at h
 have eq:dg q ((r:ℂ)*x)=(g (q+(r:ℂ)*x)-g q)-(g (q+(r:ℂ)*x)-g q-dg q ((r:ℂ)*x)):=by ring
 have hb:‖dg q ((r:ℂ)*x)‖≤36:=by
   conv_lhs=>rw [eq]
   apply (norm_sub_le _ _).trans;linarith only [h,hl]
 rw [rlin,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hb
 apply le_of_mul_le_mul_left _ hr
 calc
   _≤36:=hb
   _=r*(36*‖x‖):=by linear_combination -36*hid
#print axioms center
#print axioms dgcap
end Vu.DefectActualMesoscopicCenterBudget
