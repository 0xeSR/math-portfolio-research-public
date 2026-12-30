import scripts.DefectActualMesoscopicTrueFirstTester
/-! At energy zero, upper-half-plane positivity selects the Kesten
root *globally* for the determinant branch +1, not by an unproved
local inverse argument. The separate reversal-test branch still matters. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectActualMesoscopicCompression Vu.DefectActualWeightedCross
open Vu.DefectActualMicroscopicTransfer Vu.DefectMesoscopicQuadraticCenter
namespace Vu.DefectActualMesoscopicZeroBranch
def a(d:ℕ):ℝ:=1-2/(d:ℝ)
def zeroD(d:ℕ)(w:ℂ):ℂ:=(a d:ℂ)^2-4*w^2
theorem root(d:ℕ)(hd:3≤d):a d^2+4*(densityZero d)^2=1:=by
 have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
 have h3:(3:ℝ)≤d:=by exact_mod_cast hd
 have h:0≤(d:ℝ)-1:=by linarith only [h3]
 unfold a densityZero;rw [div_pow,Real.sq_sqrt h];field_simp [hD.ne'];ring
theorem factor(d:ℕ)(hd:3≤d)(w:ℂ):
 zeroD d w-1= -4*(w-(densityZero d:ℂ)*Complex.I)*(w+(densityZero d:ℂ)*Complex.I):=by
 have h:(a d:ℂ)^2+4*(densityZero d:ℂ)^2=1:=by exact_mod_cast root d hd
 unfold zeroD
 linear_combination (norm := (ring_nf;simp [Complex.I_sq])) h
theorem global(d:ℕ)(hd:3≤d)(w:ℂ)(hw:0≤w.im):
 4*densityZero d*‖w-(densityZero d:ℂ)*Complex.I‖≤‖zeroD d w-1‖:=by
 have hs:0<densityZero d:=densityZero_pos d hd
 have hIm:densityZero d≤‖w+(densityZero d:ℂ)*Complex.I‖:=by
   have h:=Complex.im_le_norm (w+(densityZero d:ℂ)*Complex.I)
   simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,zero_mul,add_zero] at h
   linarith only [h,hw]
 rw [factor d hd w,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat]
 nlinarith only [mul_le_mul_of_nonneg_left hIm (norm_nonneg (w-(densityZero d:ℂ)*Complex.I))]
theorem Rcap {N d:ℕ}(η:ℝ)(hd:1≤d):
 ‖R0 (N:=N) (d:=d) η‖≤1/(N:ℝ):=by
 have hD:1≤(d:ℝ):=by exact_mod_cast hd
 have hr:1≤‖(d:ℂ)-(η:ℂ)*Complex.I‖:=by
   apply hD.trans;have h:=Complex.re_le_norm ((d:ℂ)-(η:ℂ)*Complex.I)
   simpa only [Complex.sub_re,Complex.natCast_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,zero_mul,sub_zero] using h
 unfold R0;rw [norm_div,norm_one,norm_mul,Complex.norm_natCast]
 by_cases hN:N=0
 · simp [hN]
 · apply div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
   simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)
#print axioms factor
#print axioms global
#print axioms Rcap
end Vu.DefectActualMesoscopicZeroBranch
