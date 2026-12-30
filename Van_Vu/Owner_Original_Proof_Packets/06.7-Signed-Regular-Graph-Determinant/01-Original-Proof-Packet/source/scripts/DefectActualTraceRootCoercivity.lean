import scripts.DefectActualMeanBondInverse
import scripts.DefectActualLiteralSourceCaps
import scripts.DefectMesoscopicInversionTest
/-! The HY branch selects the actual McKay root. Exact quadratic
division at that root and the real-axis sign of its derivative provide
a quantitative trace-to-determinant bound. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualEdgeResolventMoments Vu.DefectActualWeightedCross
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
 Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualMeanBondInverse
 Vu.DefectSwitchingAlgebra Vu.DefectMesoscopicInversionTest
namespace Vu.DefectActualTraceRootCoercivity
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def slope (d:ℕ) (η:ℝ) (w:ℂ):ℂ:=
  let z:=(η:ℂ)*Complex.I;
  -4*(z/(d:ℂ))*(1-2/(d:ℂ)-2*z*w/(d:ℂ))-8*w
def curv (d:ℕ) (η:ℝ):ℂ:=4*(((η:ℂ)*Complex.I)/(d:ℂ))^2-4
def physicalD (N d:ℕ) (η:ℝ) (w:ℂ):ℂ:=
  let p:=(1+((η:ℂ)*Complex.I)*w)/(d:ℂ);let R:=R0 (N:=N) (d:=d) η
  (1-2*p+2*R)^2-(2*(w-R))*(2*(w-R))
theorem literal_source (G:Graph N d) (η a C:ℝ) (l:ℕ) (hd:3≤d) (hη:0<η)
    (hp:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)):
    ‖signal G η-center d η‖≤error a C d N l (param d η)/factor d:=by
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have hw:=hp.2
  have ht:empiricalTransform (LocalLaw.RegularGraph.H (N:=N) (d:=d) G) (param d η)=(factor d:ℂ)*signal G η:=by
    rw [empiricalTransform,Fintype.card_fin,←div_eq_inv_mul];exact source_trace G η hd hη
  rw [ht,kestenMcKayStieltjes_eq_transform d hd _ hz] at hw
  change ‖(factor d:ℂ)*signal G η-Vu.DefectActualMarkedTreeReference.m d (param d η)‖≤_ at hw
  rw [normalized_center d η hd hη,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos d hd)] at hw
  exact (le_div_iff₀ (factor_pos d hd)).mpr (by simpa only [mul_comm] using hw)
theorem imaginary_center (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):
    let u:=Vu.DefectUniformGraphEndpoint.cavityU d η
    center d η=((u/(1+u^2):ℝ):ℂ)*Complex.I:=by
  intro u
  have hw:=center_law d η hd hη
  have hm:center d η*(1-(g d η)^2)=g d η:=by linear_combination -hw
  have hsq:1-(g d η)^2=((1+u^2:ℝ):ℂ):=by dsimp only [g,u];rw [mul_pow,Complex.I_sq];push_cast;ring
  rw [hsq] at hm
  have hd':(1+u^2:ℝ)≠0:=by positivity
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hd')
  rw [hm,Complex.ofReal_div]
  let q:ℂ:=((1+u^2:ℝ):ℂ)
  have hq:q≠0:=Complex.ofReal_ne_zero.mpr hd'
  change (u:ℂ)*Complex.I=(u:ℂ)/q*Complex.I*q
  calc
    _=((u:ℂ)/q*q)*Complex.I:=by rw [div_mul_cancel₀ _ hq]
    _=_:=by ring
theorem neutral (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):
    Dtrace ((η:ℂ)*Complex.I) (d:ℂ) (center d η)=1:=by
  unfold Dtrace tracePolynomial;rw [←tree_edge d η hη hd]
  linear_combination -4*(Vu.DefectActualMeanBondPolynomial.center_zero _ _ (center_law d η hd hη))
theorem slope_actual (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):
    slope d η (center d η)= -(Vu.DefectUniformGraphTransportLedger.kappa d η:ℂ)*Complex.I:=by
  rw [imaginary_center d η hd hη]
  unfold slope Vu.DefectUniformGraphTransportLedger.kappa
  push_cast
  have hh:(Complex.I)^3= -Complex.I:=by rw [pow_succ,Complex.I_sq];ring
  ring_nf;rw [hh];ring
theorem corrected (N d:ℕ) (η:ℝ) (w:ℂ):
    let z:=(η:ℂ)*Complex.I;let p:=(1+z*w)/(d:ℂ);let R:=R0 (N:=N) (d:=d) η
    physicalD N d η w=Dtrace z (d:ℂ) w+4*R*(1-2*p+2*w):=by
  intro z p R;unfold physicalD Dtrace tracePolynomial;dsimp only [z,p,R];ring
theorem coercive (N d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η) (w:ℂ):
    let z:=(η:ℂ)*Complex.I;let p:=(1+z*w)/(d:ℂ);let R:=R0 (N:=N) (d:=d) η
    let e:=w-center d η;let k:=Vu.DefectUniformGraphTransportLedger.kappa d η
    ‖curv d η‖*‖e‖≤k/2→
    k/2*‖e‖≤‖physicalD N d η w-1‖+4*‖R‖*‖1-2*p+2*w‖:=by
  intro z p R e k hsmall
  have hs:=Dtrace_expand z (d:ℂ) (center d η) e
  change Dtrace z (d:ℂ) (center d η+e)=Dtrace z (d:ℂ) (center d η)+slope d η (center d η)*e+curv d η*e^2 at hs
  rw [show center d η+e=w by dsimp only [e];abel,neutral d η hd hη,slope_actual d η hd hη] at hs
  have hh:(-(k:ℂ)*Complex.I)*e=(physicalD N d η w-1)-4*R*(1-2*p+2*w)-curv d η*e^2:=by
    rw [corrected];linear_combination -hs
  have hsum:=norm_sub_le (physicalD N d η w-1) (4*R*(1-2*p+2*w))
  have h₁:=norm_sub_le ((physicalD N d η w-1)-4*R*(1-2*p+2*w)) (curv d η*e^2)
  rw [←hh,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Vu.DefectTransportCoefficient.kappa_pos d η hd hη.le),norm_mul,norm_pow] at h₁
  simp only [norm_mul,Complex.norm_ofNat] at hsum
  nlinarith only [h₁,hsum,mul_le_mul_of_nonneg_right hsmall (norm_nonneg e)]
#print axioms literal_source
#print axioms imaginary_center
#print axioms neutral
#print axioms slope_actual
#print axioms corrected
#print axioms coercive
end Vu.DefectActualTraceRootCoercivity
