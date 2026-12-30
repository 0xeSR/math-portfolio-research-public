import scripts.DefectActualTraceRootCoercivity
import scripts.DefectActualRawCovarianceLedger
/-! Exact finite simple-graph switch mean with the old edge numerator
kept explicitly. After linearizing the true physical trace at its tree
value, the remaining graphwise terms are the annealed trace-square
and the nonsingular holomorphic covariance statistic. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualTraceRootCoercivity Vu.DefectActualTreeCavityNormalization Vu.DefectActualWeightedCross
 Vu.DefectSwitchingAlgebra Vu.DefectUniformGraphTransportLedger Vu.DefectActualRawCovarianceLedger Vu.DefectActualCovarianceTraces
namespace Vu.DefectActualPhysicalTraceDrift
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def residual (G:Graph N d) (η:ℝ):ℂ:=
 B G (bare G η)+2*M G (cavityNumerator G η)-(-(kappa d η:ℂ)*Complex.I)*(signal G η-center d η)/2
theorem exact_mean (G:Graph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
  let m:=signal G η;let p:=(1+((η:ℂ)*Complex.I)*m)/(d:ℂ);let e:=m-center d η;let r:=R0 (N:=N) (d:=d) η
  residual G η=curv d η*e^2/2+4*r+8*r*(m-p)+2*(T0 G η-T2 G η):=by
  intro m p e r;let z:ℂ:=(η:ℂ)*Complex.I
  have hs:=Dtrace_expand z (d:ℂ) (center d η) e
  change Dtrace z (d:ℂ) (center d η+e)=Dtrace z (d:ℂ) (center d η)+slope d η (center d η)*e+curv d η*e^2 at hs
  rw [show center d η+e=m by unfold e;abel,neutral d η hd hη,slope_actual d η hd hη] at hs
  unfold residual;rw [exact_conditional_drift G η (by omega) hN hη]
  change (Dtrace z (d:ℂ) m-1)/2-2*M G (cavityNumerator G η)+4*r+8*r*(m-p)+2*(T0 G η-T2 G η)+2*M G (cavityNumerator G η)-(-(kappa d η:ℂ)*Complex.I)*e/2=_
  rw [hs];ring
theorem trace_bounds (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (h1:η≤1):
    ‖(N:ℂ)*T0 G η‖≤3*stat G η ∧ ‖(N:ℂ)*T2 G η‖≤3*stat G η:=by
  have h₀:hol G η false false false false=T0 G η:=by
    change B G (C G η false false*C G η false false)=_;rw [BCC G η hd,kernel_self,one_mul,Matrix.mul_one];rfl
  have h₂:hol G η false true false true=T2 G η:=BCC G η hd false true false true
  rw [←h₀,←h₂];exact ⟨(norm_bounds G η hN hd hη h1 ..).1,(norm_bounds G η hN hd hη h1 ..).1⟩
set_option maxHeartbeats 1000000 in
theorem bound (G:Graph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1):
  (N:ℝ)*‖residual G η‖≤4*(N:ℝ)*‖signal G η-center d η‖^2+32*stat G η:=by
  let m:=signal G η;let p:=(1+((η:ℂ)*Complex.I)*m)/(d:ℂ);let e:=m-center d η;let z:ℂ:=(η:ℂ)*Complex.I
  let R:=R0 (N:=N) (d:=d) η;let n:ℂ:=N
  have hu:‖(d:ℂ)⁻¹‖≤1:=by rw [norm_inv,Complex.norm_natCast];exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤d by omega))
  have hn:n≠0:=by unfold n;exact_mod_cast hN.ne'
  have hd₁:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hz:‖z‖≤1:=by simpa [z,Real.norm_eq_abs,abs_of_pos hη] using h1
  have hr:n*R=((d:ℂ)-z)⁻¹:=by
    change n*(1/(n*((d:ℂ)-z)))=_;rw [one_div,_root_.mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hn,mul_one]
  have hreal:(d:ℝ)≤‖(d:ℂ)-z‖:=by simpa [z] using Complex.re_le_norm ((d:ℂ)-z)
  have hr1:‖n*R‖≤1:=by rw [hr,norm_inv];exact inv_le_one_of_one_le₀ (hd₁.trans hreal)
  have hzu:‖z/(d:ℂ)‖≤1:=by rw [div_eq_mul_inv,norm_mul];simpa only [one_mul] using mul_le_mul hz hu (norm_nonneg _) zero_le_one
  have hcur:‖curv d η‖≤8:=by unfold curv;apply (norm_sub_le ..).trans;rw [norm_mul,norm_pow,Complex.norm_ofNat];nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hzu 2]
  have hp:‖p‖≤1+‖m‖:=by
    change ‖(1+z*m)/(d:ℂ)‖≤_;rw [div_eq_mul_inv,norm_mul];apply (mul_le_of_le_one_right (norm_nonneg _) hu).trans
    apply (norm_add_le ..).trans;rw [norm_one,norm_mul];exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hz) _
  obtain ⟨hT₁,hT₂⟩:=trace_bounds G η hN (by omega) hη h1
  have hid:n*residual G η=n*(curv d η*e^2/2)+4*(n*R)+8*(n*R)*(m-p)+2*(n*T0 G η-n*T2 G η):=by rw [exact_mean G η hN hd hη];ring
  have hEE:‖n*(curv d η*e^2/2)‖≤4*(N:ℝ)*‖e‖^2:=by rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,show ‖n‖=(N:ℝ) from Complex.norm_natCast _];nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcur (sq_nonneg ‖e‖)) (Nat.cast_nonneg N)]
  have hconst:‖4*(n*R)‖≤4:=by rw [norm_mul,Complex.norm_ofNat];linarith only [hr1]
  have hmp:‖m-p‖≤1+2*‖m‖:=by linarith only [norm_sub_le m p,hp]
  have hother:‖8*(n*R)*(m-p)‖≤8*(1+2*‖m‖):=by rw [norm_mul,norm_mul,Complex.norm_ofNat];apply (mul_le_mul (by linarith only [hr1]:8*‖n*R‖≤8) hmp (norm_nonneg _) (by norm_num)).trans_eq;rfl
  have hdif:‖2*(n*T0 G η-n*T2 G η)‖≤12*stat G η:=by rw [norm_mul,Complex.norm_ofNat];linarith only [norm_sub_le (n*T0 G η) (n*T2 G η),hT₁,hT₂]
  rw [←Complex.norm_natCast,←norm_mul];change ‖n*residual G η‖≤_;rw [hid]
  apply (norm_add_le ..).trans;apply (add_le_add_right (norm_add_le ..) _).trans;apply (add_le_add_right (add_le_add_right (norm_add_le ..) _) _).trans
  have hstat:1+‖m‖≤stat G η:=by unfold stat Vu.DefectActualQuadraticTraceTail.size;exact le_add_of_nonneg_right (norm_nonneg _)
  simp only [Complex.norm_natCast]
  change _≤4*(N:ℝ)*‖e‖^2+32*stat G η
  linarith only [hEE,hconst,hother,hdif,hstat,norm_nonneg m]
#print axioms exact_mean
#print axioms trace_bounds
#print axioms bound
end Vu.DefectActualPhysicalTraceDrift
