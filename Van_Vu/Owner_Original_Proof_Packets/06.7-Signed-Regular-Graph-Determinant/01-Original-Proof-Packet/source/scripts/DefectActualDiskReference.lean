import scripts.DefectActualSourceRescaling
import scripts.DefectActualLiteralSourceCaps
import SpectralConsequences.FiniteResolventSpectrum
import LocalLaw.ReferenceBounds
/-! Constant-reference Cauchy control needs no derivative of an unspecified
Kesten--McKay branch: the positive physical root is Lipschitz to i at the
bulk center by its exact quadratic. -/
noncomputable section
open LocalLaw Matrix Metric Set
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectActualSpectralLog Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualHolomorphicTrace Vu.DefectActualWeightedCross
 Vu.DefectActualConditionalSwitchDrift Vu.DefectActualCovarianceTraces
namespace Vu.DefectActualDiskReference
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def boundary (d:ℕ):ℂ:=rationalTreeReference (d-1) Complex.I
theorem root_zero (w:ℂ) (hw:0<w.im):‖semicircleRoot w-Complex.I‖≤‖w‖:=by
  let r:=semicircleRoot w
  have hI:1≤‖r+Complex.I‖:=by
    have h:=Complex.im_le_norm (r+Complex.I);rw [Complex.add_im,Complex.I_im] at h
    linarith only [h,semicircleRoot_im_pos hw]
  have hh:(r-Complex.I)*(r+Complex.I)= -w*r:=by
    calc
      _=r^2-Complex.I^2:=by ring
      _=_:=by rw [Complex.I_sq];linear_combination semicircleRoot_equation w
  have hprod:=congrArg norm hh
  simp only [norm_mul,norm_neg] at hprod
  calc
    ‖r-Complex.I‖≤‖r-Complex.I‖*‖r+Complex.I‖:=le_mul_of_one_le_right (norm_nonneg _) hI
    _=‖w‖*‖r‖:=hprod
    _≤‖w‖:=mul_le_of_le_one_right (norm_nonneg _) (semicircleRoot_norm_le_one _)
theorem ref_zero (d:ℕ) (hd:3≤d) (w:ℂ) (hw:0<w.im):
  ‖kestenMcKayStieltjes d w-boundary d‖≤6*‖w‖:=by
  rw [kestenMcKayStieltjes_eq_transform d hd w hw,kestenMcKayTransform_eq d hd _ w (semicircleRoot_equation w) hw (semicircleRoot_im_pos hw).le]
  exact (rationalTreeReference_lipschitz (d-1) (by omega) _ _ (semicircleRoot_norm_le_one _) Complex.norm_I.le).trans
    (mul_le_mul_of_nonneg_left (root_zero w hw) (by norm_num))
theorem native_trace (G:Graph N d) (z:ℂ) (hd:3≤d) (hz:0<z.im):
  empiricalTransform (LocalLaw.RegularGraph.H (N:=N) (d:=d) G) (z/(factor d:ℂ))=(factor d:ℂ)*m G z:=by
  rw [empiricalTransform,Fintype.card_fin,←div_eq_inv_mul]
  change (LocalLaw.RegularGraph.G (N:=N) (d:=d) G (z/(factor d:ℂ))).trace/(N:ℂ)=(factor d:ℂ)*m G z
  rw [source_raw G z hd hz,Matrix.trace_smul,smul_eq_mul]
  unfold raw m
  rw [SpectralConsequences.trace_green_eq_sum_eigenvalues _ (shifted_adjacency_hermitian G) z hz]
  rw [mul_div_assoc];rfl
theorem literal (G:Graph N d) (z:ℂ) (hd:3≤d) (hz:0<z.im) (a C:ℝ) (l:ℕ)
    (hp:RealSourceLocalLawAt (by omega) a l C (z/(factor d:ℂ)) (G:LocalLaw.RegularGraph N d)):
    ‖m G z-boundary d/(factor d:ℂ)‖≤
      error a C d N l (z/(factor d:ℂ))/factor d+6*‖z‖/(factor d)^2:=by
  let f:=factor d;let w:=z/(f:ℂ);let B:=boundary d
  have hf:0<f:=factor_pos d hd
  have hfc:(f:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hf.ne'
  have hw:0<w.im:=by simpa only [w,Complex.div_ofReal_im] using div_pos hz hf
  have h₁:=hp.2
  rw [native_trace G z hd hz] at h₁
  have h₂:=ref_zero d hd w hw
  have hadd:=dist_triangle ((f:ℂ)*m G z) (kestenMcKayStieltjes d w) B
  simp only [dist_eq_norm] at hadd
  have h₃:=hadd.trans (add_le_add h₁ h₂)
  have he:(f:ℂ)*m G z-B=(f:ℂ)*(m G z-B/(f:ℂ)):=by field_simp;ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hf] at h₃
  have hn:‖w‖=‖z‖/f:=by simp [w,norm_div,Real.norm_eq_abs,abs_of_pos hf]
  rw [hn] at h₃
  calc
    _≤(error a C d N l w+6*(‖z‖/f))/f:=(le_div_iff₀ hf).mpr (by simpa only [mul_comm] using h₃)
    _=_:=by change (_+6*(‖z‖/f))/f=_/f+6*‖z‖/f^2;field_simp [hf.ne'];ring
#print axioms root_zero
#print axioms ref_zero
#print axioms native_trace
#print axioms literal
end Vu.DefectActualDiskReference
