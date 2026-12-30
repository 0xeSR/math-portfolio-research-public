import scripts.DefectActualTraceRootCoercivity
import scripts.DefectActualPotentialDeriv
/-! At imaginary height the real projection of the complex switching
drift is *exactly* the true derivative of the centered graph log
determinant, with the graph-size factor retained. -/
noncomputable section
open scoped Classical BigOperators
open Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualTraceRootCoercivity Vu.DefectActualTreeCavityNormalization Vu.DefectUniformGraphTransportLedger
 Vu.DefectActualPotentialDeriv
namespace Vu.DefectActualTraceDriftDerivative
theorem actual {N d:ℕ} (G:RegularGraph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
   ((-(kappa d η:ℂ)*Complex.I)*(signal G η-center d η)/2).re=
       kappa d η/(2*(N:ℝ))*centeredLogDerivative N d η G:=by
  let n:ℝ:=N;have hn:n≠0:=by unfold n;exact_mod_cast hN.ne'
  let t:ℂ:=(shifted G η)⁻¹.trace;let m:ℝ:=cavityU d η/(1+(cavityU d η)^2)
  have hs:(signal G η).im=t.im/n:=by unfold signal;change (t/(n:ℂ)).im=_;rw [Complex.div_ofReal_im]
  have hm:(center d η).im=m:=by rw [imaginary_center d η hd hη];change ((m:ℂ)*Complex.I).im=m;rw [Complex.mul_im];simp
  have hD:centeredLogDerivative N d η G=t.im-n*m:=rfl
  have h(z:ℂ):((-(kappa d η:ℂ)*Complex.I)*z/2).re=kappa d η*z.im/2:=by
    rw [←Complex.ofReal_ofNat (n:=2),Complex.div_ofReal_re,Complex.mul_re]
    simp [Complex.mul_I_re,Complex.mul_I_im]
  rw [h,Complex.sub_im,hs,hm,hD];change _=kappa d η/(2*n)*_;field_simp [hn];ring_nf;simp
#print axioms actual
end Vu.DefectActualTraceDriftDerivative
