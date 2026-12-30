import scripts.DefectActualNativeTraceWindow
import scripts.DefectActualTraceIntegralCoefficients
import scripts.DefectActualTraceIntegratedMajorant
/-! Actual polynomial-height trace budget with integrable upper envelope,
after scaling by the graph order. -/
noncomputable section
open LocalLaw Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualNativeTraceWindow
 Vu.DefectActualTraceIntegralCoefficients Vu.DefectActualTraceIntegratedMajorant
 Vu.DefectActualVariableRadiusTail Vu.DefectActualBicyclicFlux Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualTraceScaledPoint
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem scalar (a η α p B f g z K Q:ℝ) (ha:1≤a) (hη:0<η) (hvη:1/a≤η)
  (hK:0≤K) (hB:0≤B) (hB₁:B+1/a≤1) (hg:0≤g) (hz:a*z≤6+g*η^(-p))
  (hQ:Q≤K*((B+f*(2*η)^α)*(a*η)⁻¹+(B+1/a)*((a*η)⁻¹+z)+(1/a)^2)+(1/η+1)^2*(2/a^4)):
  a*Q≤ major (K*(2*B+1/a)) (K*(f*2^α)) (K*g) (7*K+8) α p η:=by
  have hapos:0<a:=by linarith
  have hrec:1/a≤1:=(one_div_le_one_div_of_le zero_lt_one ha).trans_eq (by norm_num)
  have hzz:(B+1/a)*(a*z)≤6+g*η^(-p):=
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans ((mul_le_mul_of_nonneg_right hB₁ (by positivity)).trans_eq (one_mul _))
  have hcap:=cap a η ha hvη
  have hrat:a*((B+f*(2*η)^α)*(a*η)⁻¹+(B+1/a)*((a*η)⁻¹+z)+(1/a)^2)=
    (2*B+1/a)*η⁻¹+f*2^α*η^(α-1)+(B+1/a)*(a*z)+1/a:=by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hη.le,Real.rpow_sub_one hη.ne'];field_simp [hapos.ne',hη.ne'];ring
  have hbound:=add_le_add (add_le_add_left hzz ((2*B+1/a)*η⁻¹+f*2^α*η^(α-1))) hrec
  have hh:=add_le_add (mul_le_mul_of_nonneg_left hbound hK) hcap
  apply (mul_le_mul_of_nonneg_left hQ hapos.le).trans
  rw [mul_add,←mul_assoc a K,mul_comm a K,mul_assoc K a,hrat]
  apply hh.trans_eq;unfold major;ring
def energy (N d R:ℕ) (η:ℝ):ℝ:=𝔼 G:Graph N d,if good R G then ‖Vu.DefectActualEdgeResolventMoments.signal G η-center d η‖^2 else 0
set_option maxHeartbeats 1000000 in
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    let α:=exponent d γ;let K:=C₀ d;let B:=b d N β
    Nonempty (Graph N d)→1/(N:ℝ)≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
    (N:ℝ)*energy N d R η≤ major (K*(2*B+1/(N:ℝ))) (K*(coef d*2^α)) (K*gC d) (7*K+8) α (2*γ) η:=by
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  have hv:Tendsto (fun N:ℕ=>1/(N:ℝ)) atTop (𝓝 0):=by simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto _ (atTop:Filter ℕ) (𝓝 (0:ℝ)))
  have hband:Tendsto (fun N:ℕ=>b d N β+1/(N:ℝ)) atTop (𝓝 0):=by simpa only [add_zero] using (band_vanish d β hβ).add hv
  filter_upwards [Vu.DefectActualNativeTraceWindow.actual d 4 c β γ hd hc hc₁ hβ hβc hγ hγβ,hn'.eventually (exc_bound d c γ hd hc.le hc₁ hγ.le),hn'.eventually (eventually_ge_atTop 1),
    hn'.eventually (hband.eventually_le_const zero_lt_one),hη'.eventually (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y),(hη'.mono_right nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1)] with w hQ hb hn hB hη h1
  intro N η R α K B hG hu hX
  have hn₁:1≤(N:ℝ):=by exact_mod_cast hn
  have hfac:=factor_pos d hd
  have hfR:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hB₀:0≤B₀ d:=by unfold B₀;positivity
  have hk:0≤K:=by dsimp only [K,C₀,Vu.DefectActualTraceScalarRate.C,Vu.DefectActualTraceScalarRate.innerC,Vu.DefectActualSharpTraceLedger.constant];positivity
  have hlog:0≤Real.log (N:ℝ):=Real.log_nonneg hn₁
  have hC:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  have hb₀:0≤B:=by unfold B b Vu.DefectActualHYEnvelopeLimit.band;positivity
  have hg:0≤gC d:=by unfold gC Vu.DefectActualCommonStarScale.c₁ Vu.DefectActualCommonStarScale.c₂;positivity
  exact scalar _ _ _ _ _ _ _ _ _ _ hn₁ hη hu hk hb₀ hB hg (by simpa only [neg_mul] using hb hG η hu h1) (hQ hG hu hX)
#print axioms scalar
#print axioms actual
end Vu.DefectActualTraceScaledPoint
