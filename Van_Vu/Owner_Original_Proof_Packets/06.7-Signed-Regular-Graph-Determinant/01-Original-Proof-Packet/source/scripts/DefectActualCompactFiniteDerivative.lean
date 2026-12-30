import scripts.DefectActualCompactWeightedTrace
import scripts.DefectActualConditionedErrorIdentities
noncomputable section
open scoped Classical BigOperators
open Vu.DefectActualCompactMeasureComparison Vu.DefectActualCompactPhysicalEnergy
open Vu.DefectActualCompactImaginaryRelease Vu.DefectActualBicyclicFlux Vu.DefectActualConditionedPhysicalMoment
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualPotentialDeriv Vu.DefectActualSwitchTransportODE
open Vu.DefectGeometryConditionedBand Vu.DefectUniformGraphTransportLedger Vu.DefectActualClippedChartGuards
namespace Vu.DefectActualCompactFiniteDerivative
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
theorem opposite (G:Graph N d)(η t:ℝ):star (φ G η t)=φ G η (-t):=by
 unfold φ Vu.DefectReversiblePhaseStationarity.phase
 rw [Complex.star_def,←Complex.exp_conj];congr 1;simp [map_mul]
theorem derivForm (G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η):
 centeredLogDerivative N d η G=(N:ℝ)*(signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η).im:=by
 rw [(refs d η hd hη).1]
 simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
 unfold centeredLogDerivative signal;rw [show (N:ℂ)=((N:ℝ):ℂ) by norm_cast,Complex.div_ofReal_im]
 let n:ℝ:=N;let v:=((Vu.DefectActualSimpleSwitchRatio.shifted G η)⁻¹).trace.im;let a:=Vu.DefectActualCompactReversalRoot.mu d η
 change v-n*a=n*(v/n-a);rw [mul_sub];congr 1
 have hz:n≠0:=by unfold n;exact_mod_cast hn.ne'
 field_simp [hz]
theorem actual(R:ℕ)(η u K:ℝ)(hd:3≤d)(hn:0<N)(hη:0<η)(hfrac:1/2≤‖fraction (good (N:=N) (d:=d) R)‖)
 (hw:∀t:ℝ,|t|≤|phaseScale N u|→‖masked (good R) (fun G:Graph N d=>φ G η t*(signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η))‖≤K/(N:ℝ)):
 ‖deriv (conditionedChar N d (good R) u) η‖≤2*|u| * K/Real.sqrt (Real.log (N:ℝ)):=by
 let t:=phaseScale N u;let P:=good (N:=N) (d:=d) R
 let F:=fun G:Graph N d=>φ G η t
 let W:=fun G:Graph N d=>signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η
 have hp:=hw t le_rfl
 have hm:‖masked P (fun G=>star (F G)*W G)‖≤K/(N:ℝ):=by simpa only [F,opposite,abs_neg] using hw (-t) (by simp only [abs_neg,t,le_refl])
 have hv:=conditioned P (fun G=>F G*((W G).im:ℂ)) (K/(N:ℝ)) hfrac (weighted P F W _ hp hm)
 have he:goodExpect P (fun G:Graph N d=>(centeredLogDerivative N d η G:ℂ)*Vu.DefectLevyBridge.phase u (heightNormalized N d η G))=
      (N:ℂ)*goodExpect P (fun G:Graph N d=>F G*((W G).im:ℂ)):=by
   unfold goodExpect;rw [Finset.mul_expect];apply Finset.expect_congr rfl;intro G _
   change ((centeredLogDerivative N d η G.val:ℝ):ℂ)*Vu.DefectLevyBridge.phase u (heightNormalized N d η G.val)=(N:ℂ)*(F G.val*((W G.val).im:ℂ))
   rw [←phase_weight_exact G.val u η,derivForm G.val η hn hd hη];push_cast
   dsimp only [F,φ,t,W];ring
 rw [(conditionedChar_deriv N d P u η hd hη).deriv,he,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
 have hx:0≤|u|/Real.sqrt (Real.log (N:ℝ)):=div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
 apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N)) hx).trans_eq
 have hn':(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 field_simp [hn'];ring
#print axioms opposite
#print axioms derivForm
#print axioms actual
end Vu.DefectActualCompactFiniteDerivative
