import scripts.DefectActualMesoscopicFiniteBranch
import scripts.DefectActualMesoscopicMeanSlope
/-! A deterministic descent step for the physical graph trace.
The true Stieltjes branch remains near iσ throughout each geometric
height interval, and sufficiently small test at its lower edge restarts
the stronger near-root condition. Constants are finite and explicit. -/
noncomputable section
open scoped Classical
open Vu.DefectActualMesoscopicCompression Vu.DefectActualMicroscopicTransfer
open Vu.DefectActualMesoscopicZeroBranch Vu.DefectActualMesoscopicFiniteBranch
open Vu.DefectActualMesoscopicHeightStep Vu.DefectActualMesoscopicRemovableTest Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicBranchRestart
def root(d:ℕ):ℂ:=(densityZero d:ℂ)*Complex.I
def rad(d:ℕ):ℝ:=densityZero d/1000
theorem density(d:ℕ)(hd:3≤d):densityZero d≤1:=by
 have h:=Vu.DefectActualMesoscopicZeroBranch.root d hd
 nlinarith only [h,sq_nonneg (a d),sq_nonneg (densityZero d-1)]
theorem rootnorm(d:ℕ)(hd:3≤d):‖root d‖=densityZero d:=by
 unfold root;rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (densityZero_pos d hd)]
theorem weakCap(d:ℕ)(hd:3≤d)(w:ℂ)(hw:‖w-root d‖≤2*rad d):‖w‖≤2:=by
 have h:‖w‖≤‖w-root d‖+‖root d‖:=by simpa only [sub_add_cancel] using norm_add_le (w-root d) (root d)
 rw [rootnorm d hd] at h;unfold rad at hw;linarith only [h,hw,density d hd]
theorem stable {N d:ℕ}(hn:0<N)(hd:3≤d){η:ℝ}(hη:0≤η)(hη₁:η≤1)(w:ℂ)(hw:‖w-root d‖≤2*rad d)(hs:η+1/(N:ℝ)≤1/10000):
 ‖D N d η w-1‖≤1/9:=by
 have h2:=weakCap d hd w hw
 have he:‖zeroD d w-1‖≤24*rad d:=by
   rw [factor d hd w,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat]
   have hplus:‖w+root d‖≤3:=(norm_add_le _ _).trans (by rw [rootnorm d hd];linarith only [h2,density d hd])
   have h:=mul_le_mul (mul_le_mul_of_nonneg_left hw (show 0≤(4:ℝ) by norm_num)) hplus (norm_nonneg _) (by unfold rad;have hh:=densityZero_pos d hd;positivity)
   exact h.trans_eq (by ring)
 have hp:=perturb hn hd hη hη₁ w
 have hh:‖D N d η w-1‖≤‖D N d η w-zeroD d w‖+‖zeroD d w-1‖:=norm_sub_le_norm_sub_add_norm_sub .. 
 have hc:(1+‖w‖)^2≤9:=by nlinarith only [pow_le_pow_left₀ (by positivity:0≤1+‖w‖) (add_le_add_left h2 1) 2]
 have h:=mul_le_mul (mul_le_mul_of_nonneg_left hs (show 0≤(28:ℝ) by norm_num)) hc (sq_nonneg _) (by norm_num)
 unfold rad at he;linarith only [hh,hp,h,he,density d hd]
theorem restart {N d:ℕ}(hn:0<N)(hd:3≤d){η:ℝ}(hη:0≤η)(hη₁:η≤1)(w:ℂ)(hw:‖w-root d‖≤2*rad d)(hi:0≤w.im)
 (hs:η+1/(N:ℝ)≤1/10000)(hε:252*(η+1/(N:ℝ))≤densityZero d*rad d)(hg:‖g (D N d η w)‖≤densityZero d*rad d):
 ‖w-root d‖≤rad d:=by
 have H:=Vu.DefectActualMesoscopicFiniteBranch.actual hn hd hη hη₁ w hi (stable hn hd hη hη₁ w hw hs)
 have h2:=weakCap d hd w hw
 have hc:(1+‖w‖)^2≤9:=by nlinarith only [pow_le_pow_left₀ (by positivity:0≤1+‖w‖) (add_le_add_left h2 1) 2]
 have hp:=mul_le_mul_of_nonneg_left hc (show 0≤28*(η+1/(N:ℝ)) by positivity)
 have hσ:=densityZero_pos d hd;have hr:0<rad d:=div_pos hσ (by norm_num)
 apply le_of_mul_le_mul_left _ (show 0<4*densityZero d by positivity)
 change 4*densityZero d*‖w-(densityZero d:ℂ)*Complex.I‖≤_
 nlinarith only [H,hε,hg,hp,mul_nonneg hσ.le hr.le]
theorem step {N d:ℕ}(G:Graph N d)(hd:3≤d)(a b:ℝ)(ha:0<a)(hab:a≤b)(hstep:(b-a)/a≤rad d/4)
 (hseed:‖signal G b-root d‖≤rad d):
 ‖signal G a-root d‖≤2*rad d:=by
 have hσ:=densityZero_pos d hd;have hr:0≤rad d:=div_nonneg hσ.le (by norm_num)
 have hcap:=weakCap d hd (signal G b) (by linarith only [hr,hseed])
 have h:=Vu.DefectActualMesoscopicHeightStep.actual G a b ha hab
 have hi:= (Complex.im_le_norm (signal G b)).trans hcap
 have hh:=mul_le_mul_of_nonneg_left hi (div_nonneg (sub_nonneg.mpr hab) ha.le)
 have hs:=norm_sub_le_norm_sub_add_norm_sub (signal G a) (signal G b) (root d)
 linarith only [hs,h,hseed,hh,hstep,hr]
#print axioms stable
#print axioms restart
#print axioms step
end Vu.DefectActualMesoscopicBranchRestart
