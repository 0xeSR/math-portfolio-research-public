import scripts.DefectActualCompactMeasureComparison
import scripts.DefectActualCompactAveraging
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualBicyclicFlux Vu.DefectActualCompactMeasureComparison Vu.DefectActualCompactPhysicalEnergy
open Vu.DefectActualCompactPhysicalBias Vu.DefectActualCompactReversalRoot Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualClippedChartGuards Vu.DefectActualWeightedCross
namespace Vu.DefectActualCompactWeightedTrace
variable {N d:ℕ}
def A(d:ℕ):ℝ:=2*(2*(d:ℝ)+4)+12
def B(h:ℝ):ℝ:=1+54*(M h)^2
def K(d:ℕ)(h H C T:ℝ):ℝ:=(48*T*(M h)^2*C+1+A d+B h*C)/(4*Vu.DefectUniformGraphEndpoint.cavityU d H)
theorem row(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η h:ℝ)(hd:3≤d)(hn:0<N)(hh:0<h)(hη:h≤η):
 ‖V G η-(-Complex.I*(Vu.DefectActualCompactReversalRoot.slope d η:ℂ))*(signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η)‖≤A d/(N:ℝ)+B h*energyAt G η:=by
 let z:ℂ:=-Complex.I*(Vu.DefectActualCompactReversalRoot.slope d η:ℂ)
 let w:=signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η
 let q:=R0 (N:=N) (d:=d) η
 let b:ℂ:=4*(bond d η:ℂ)+8*Vu.DefectActualCompactPhysicalEnergy.m d η
 have hbias:=bias G η h hd hn hh hη
 have ha:‖(bond d η:ℂ)‖≤1:=(refBounds d η h hd hh (hh.trans_le hη)).2.1
 have hm:=Vu.DefectActualHYMarkedDeletion.center_norm d η hd (hh.trans_le hη)
 have hb:‖b‖≤12:=by
   unfold b;apply (norm_add_le ..).trans;rw [norm_mul,norm_mul,show ‖(4:ℂ)‖=(4:ℝ) by norm_num,show ‖(8:ℂ)‖=(8:ℝ) by norm_num];change _+8*‖Vu.DefectActualTreeCavityNormalization.center d η‖≤_;linarith only [ha,hm]
 have hq:=Vu.DefectActualCompactSlopeCap.cross N d η (by omega)
 have hbr:‖b*q‖≤12/(N:ℝ):=by rw [norm_mul];exact (mul_le_mul hb hq (norm_nonneg _) (by norm_num)).trans_eq (by ring)
 change ‖V G η-z*w‖≤_
 apply (norm_sub_le_norm_sub_add_norm_sub _ (z*w+b*q) _).trans
 rw [add_sub_cancel_left]
 change ‖V G η-(z*w+b*q)‖≤_ at hbias
 exact (add_le_add hbias hbr).trans_eq (by unfold A B;ring)
theorem actual [Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph N d)](R:ℕ)(η h H t T E:ℝ)(hd:3≤d)(hn:0<N)(hh:0<h)(hl:h≤η)(hu:η≤H)
 (hT:|t|≤T)(_hE:0≤E)(he:cost (N:=N) (d:=d) R η≤E/(N:ℝ))(hf:Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)≤1/(N:ℝ)):
 ‖masked (good R) (fun G:Vu.DefectUniformGraphEndpoint.RegularGraph N d=>φ G η t*(signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η))‖≤K d h H E T/(N:ℝ):=by
 let n:ℝ:=N;let z:ℂ:=-Complex.I*(Vu.DefectActualCompactReversalRoot.slope d η:ℂ)
 let s:=4*Vu.DefectUniformGraphEndpoint.cavityU d H
 have hlo:=Vu.DefectActualCompactSlopeCap.lower d η H hd (hh.trans_le hl) hu
 have hz:s≤‖z‖:=by dsimp only [z];rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (centre d η hd (hh.trans_le hl)).2.2.2];exact hlo.2
 have hnn:0<n:=Nat.cast_pos.mpr hn
 have he₀:0≤cost (N:=N) (d:=d) R η:=Finset.expect_nonneg (fun _ _=>by split <;> first | exact le_rfl | exact Finset.expect_nonneg (fun _ _=>by unfold DefectMesoscopicQuadraticCenter.energy;positivity))
 have hs:=stationary (N:=N) (d:=d) R η h t hd hh hl
 have h₁:48*|t| * (M h)^2≤48*T*(M h)^2:=by gcongr
 have hst:=hs.trans (add_le_add (mul_le_mul h₁ he he₀ (by have ht:0≤T:=(abs_nonneg t).trans hT;positivity)) hf)
 have hw:=Vu.DefectActualCompactAveraging.weighted (good R) (fun G=>φ G η t) (fun G=>signal G η-Vu.DefectActualCompactPhysicalEnergy.m d η)
   (fun G=>V G η) (fun G=>energyAt G η) z (A d/n) (B h) (E/n) _
   (fun G=>(Vu.DefectReversiblePhaseStationarity.phase_norm _ _).le) (by unfold A;positivity) (by unfold B;positivity)
   (fun G=>Finset.expect_nonneg (fun _ _=>by unfold DefectMesoscopicQuadraticCenter.energy;positivity)) (fun G _=>row G η h hd hn hh hl) hst he
 have h':= (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans hw
 unfold K;change _≤(_/s)/n
 rw [div_div, mul_comm s n, ←div_div];apply (le_div_iff₀ hlo.1).mpr
 exact (mul_comm ..).le.trans (h'.trans_eq (by dsimp only [n];ring))
#print axioms row
#print axioms actual
end Vu.DefectActualCompactWeightedTrace
