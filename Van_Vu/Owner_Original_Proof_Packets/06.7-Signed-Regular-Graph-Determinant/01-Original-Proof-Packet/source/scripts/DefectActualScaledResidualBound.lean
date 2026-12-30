import scripts.DefectActualUniversalResidual
import scripts.DefectActualGeometryMass
/-! Cancellation of the potentially dangerous N in the stationary
equation by the *actual* normalization mass and drift coefficient. -/
noncomputable section
open LocalLaw Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualSwitchTransportODE Vu.DefectGeometryConditionedBand Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualConditionedPhysicalMoment Vu.DefectActualGeometryMass Vu.DefectUniformGraphEndpoint
 Vu.DefectUniformGraphTransportLedger Vu.DefectReversiblePhaseStationarity Vu.DefectActualUniversalResidual
namespace Vu.DefectActualScaledResidualBound
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem eventually_small_frequency (u:ℝ):∀ᶠ N:ℕ in atTop,|phaseScale N u|≤1:=by
 have hsqrt:Tendsto Real.sqrt atTop atTop:=by change Tendsto (fun x:ℝ=>Real.sqrt x) atTop atTop;simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)
 have ht:Tendsto (fun N:ℕ=>Real.sqrt (Real.log (N:ℝ))) atTop atTop:=hsqrt.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
 filter_upwards [ht.eventually_ge_atTop (|u|+1)] with N h
 have h₁:0<Real.sqrt (Real.log (N:ℝ)):=lt_of_lt_of_le (by positivity) h
 unfold phaseScale;rw [abs_div,abs_of_pos h₁,div_le_one h₁];linarith only [h]
theorem nonempty (p:Graph N d→Prop)(hn:0<N)(hd:0<d)(hb:1/2≤‖fraction p‖):Nonempty (GoodProposal p):=by
 apply Fintype.card_pos_iff.mp;rw [goodProposal_card]
 have hcard:0<Fintype.card {g//p g}:=by
   by_contra! e;have ha:Fintype.card {g//p g}=0:=by omega
   unfold fraction at hb;rw [ha,Nat.cast_zero,zero_div,norm_zero] at hb;norm_num at hb
 positivity
theorem scalar (n f k K x y z R A B C M:ℝ)
 (hn:0<n)(hf:1/2≤f)(hk:0<k)(hK:k≤K)(hx:0≤x)(hy:0≤y)(hz:0≤z)(hR:0≤R)
 (ha:n*f*x≤A*M)(hb:n*f*y≤B*M)(hc:n*f*z≤C*M)
 (hr:R≤(x+y+4*z)/(K/(2*n))):
 R≤(4*(A+B+4*C)/k)*M:=by
 have h₁:=mul_le_mul_of_nonneg_right hf (mul_nonneg hn.le hx)
 have h₂:=mul_le_mul_of_nonneg_right hf (mul_nonneg hn.le hy)
 have h₃:=mul_le_mul_of_nonneg_right hf (mul_nonneg hn.le hz)
 have hK₀:=hk.trans_le hK
 rw [div_div_eq_mul_div,le_div_iff₀ hK₀] at hr
 have hleft:=mul_le_mul_of_nonneg_left hK hR
 rw [div_mul_eq_mul_div,le_div_iff₀ hk]
 nlinarith only [h₁,h₂,h₃,ha,hb,hc,hr,hleft]
theorem actual (p:Graph N d→Prop)(q:Proposal N d→Prop)(η u k A B C M:ℝ)(hn:1<N)(hd:3≤d)(hη:0<η)
 (hk:0<k)(hK:k≤kappa d η)(hs:|phaseScale N u|≤1)(hf:1/2≤‖fraction p‖)
 (ha:(N:ℝ)*‖fraction p‖*‖driftError p q u η‖≤A*M)
 (hb:(N:ℝ)*‖fraction p‖*‖varianceError p q u η‖≤B*M)
 (hc:(N:ℝ)*‖fraction p‖*(𝔼 s:GoodProposal p,|increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s|^3)≤C*M):
 ‖physical p u η‖≤(4*(A+B+4*C)/k)*M:=by
 letI:=nonempty p (by omega) (by omega) hf
 let x:=‖driftError p q u η‖;let y:=‖varianceError p q u η‖
 let z:=𝔼 s:GoodProposal p,|increment (goodSwitchEquiv p q) (fun w=>centeredX η (graphOf w.val)) s|^3
 have hx:0≤x:=norm_nonneg _;have hy:0≤y:=norm_nonneg _;have hz:0≤z:=Finset.expect_nonneg (fun _ _=>by positivity)
 have hT:‖phaseT N u‖≤1:=by simpa only [phaseT,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using hs
 have hV:‖phaseV N u/2‖≤1:=by rw [norm_div,phaseV,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat];linarith only [pow_le_pow_left₀ (abs_nonneg _) hs 2]
 have hQ:4*|phaseScale N u|^3≤4:=by have hp:=pow_le_pow_left₀ (abs_nonneg _) hs 3;norm_num at hp;linarith
 have hkk:‖driftK N d η‖=kappa d η/(2*(N:ℝ)):=by unfold driftK;rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hk.trans_le hK)]
 have hr:=actual_transport_residual_bound p q u η hn hd hη
 rw [identify p q u η hn hd hη,hkk] at hr
 apply scalar (N:ℝ) ‖fraction p‖ k (kappa d η) x y z ‖physical p u η‖ A B C M (by exact_mod_cast (show 0<N by omega)) hf hk hK hx hy hz (norm_nonneg _) ha hb hc
 apply hr.trans;apply div_le_div_of_nonneg_right _ (div_nonneg (hk.le.trans hK) (by positivity))
 change ‖phaseT N u‖*x+‖phaseV N u/2‖*y+(4*|phaseScale N u|^3)*z≤x+y+4*z
 linarith only [mul_le_mul_of_nonneg_right hT hx,mul_le_mul_of_nonneg_right hV hy,mul_le_mul_of_nonneg_right hQ hz]
#print axioms eventually_small_frequency
#print axioms nonempty
#print axioms scalar
#print axioms actual
end Vu.DefectActualScaledResidualBound
