import scripts.DefectActualTraceScaledPoint
import scripts.DefectActualTraceOriginalCutoff
import scripts.DefectActualTracePositiveHeightContinuity
/-! The physical annealed trace-square contribution to drift is negligible in the
ordered small-height limit at the original polylog smooth cutoff. No local-law,
derivative, independence or integrability assumption remains. -/
noncomputable section
open LocalLaw Filter MeasureTheory Set
open scoped Topology Classical BigOperators
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualTraceScaledPoint Vu.DefectActualNativeTraceWindow
 Vu.DefectActualTraceIntegralCoefficients Vu.DefectActualTraceIntegratedMajorant Vu.DefectActualVariableRadiusTail
 Vu.DefectUniformGraphEndpoint Vu.DefectActualTraceOriginalCutoff Vu.DefectActualSourceRescaling
namespace Vu.DefectActualAnnealedTraceIntegral
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def integrated (d N:ℕ) (c H:ℝ):ℝ:=
   ∫η in (etaLower N 401)..H,(N:ℝ)*energy N d (logarithmicRadius (c/4) d N) η
def err (d N:ℕ) (β γ H:ℝ):ℝ:=
  let K:=C₀ d;let α:=exponent d γ;let p:=2*γ
  K*(2*b d N β+1/(N:ℝ))*Real.log (N:ℝ)+K*(coef d*2^α)*H^α/α+
    K*gC d*H^(1-p)/(1-p)+(7*K+8)*H
theorem bound (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∀ᶠ w:ℕ×ℝ in joint,Nonempty (Graph w.1 d)→etaLower w.1 401≤w.2→integrated d w.1 c w.2≤err d w.1 β γ w.2:=by
  have hpt:=Vu.DefectActualTraceScaledPoint.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ
  obtain ⟨p,hp,q,hq,hrow⟩:=eventually_prod_iff.mp hpt
  obtain ⟨H₀,hH₀,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hHH:(0:ℝ)<H₀:=hH₀
  filter_upwards [hn'.eventually hp,hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),
    (hη'.mono_right nhdsWithin_le_nhds).eventually_lt_const hHH,(hη'.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one] with w hpn hN hlogn hsmall h1
  intro hG hband
  let N:=w.1;let H:=w.2;let lo:=etaLower N 401
  have hN':1<N:=by omega
  have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 hN'
  have hL:1≤Real.log (N:ℝ):=(le_max_left _ _).trans hlogn
  have hf:factor d≤Real.log (N:ℝ):=(le_max_right _ _).trans hlogn
  have hw₀:=eligible N d lo hd (by omega) hL hf le_rfl
  let K:=C₀ d;let α:=exponent d γ;let B:=b d N β;let R:=logarithmicRadius (c/4) d N
  have hfac:=Vu.DefectActualTreeCavityNormalization.factor_pos d hd
  have hfR:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hB₀:0≤B₀ d:=by unfold B₀;positivity
  have hK:0≤K:=by dsimp only [K,C₀,Vu.DefectActualTraceScalarRate.C,Vu.DefectActualTraceScalarRate.innerC,Vu.DefectActualSharpTraceLedger.constant];positivity
  have hC:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  have hB:0≤B:=by dsimp only [B,b,Vu.DefectActualHYEnvelopeLimit.band];positivity
  have hf₁:(0:ℝ)≤(d:ℝ)-1:=by
    have hh:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith only [hh]
  have hcoef:0≤coef d:=by unfold coef;positivity
  have hg:0≤gC d:=by unfold gC Vu.DefectActualCommonStarScale.c₁ Vu.DefectActualCommonStarScale.c₂;positivity
  have hα:=exponent_pos d hd γ hγ
  have hγ₁:2*γ<1:=by linarith only [hc₁,hβc,hγβ]
  have hnn(η:ℝ):0≤energy N d R η:=Finset.expect_nonneg (fun _ _=>by split <;> positivity)
  apply mono (fun η=>(N:ℝ)*energy N d R η) (K*(2*B+1/(N:ℝ))) (K*(coef d*2^α)) (K*gC d) (7*K+8) α (2*γ) lo H N hlo hband hw₀.1 h1 hn (by positivity) (by positivity) (by positivity) (by positivity) hα hγ₁ (fun η _=>mul_nonneg hn.le (hnn η))
  intro η hη
  have he:=eligible N d η hd (by omega) hL hf hη.1
  exact hrow hpn (hinc ⟨hlo.trans_le hη.1,hη.2.trans_lt hsmall⟩) hG he.1 he.2
theorem error_vanish (d:ℕ) (β γ:ℝ) (hd:3≤d) (hβ:0<β) (hγ:0<γ) (hγ₁:2*γ<1):
   Tendsto (fun w:ℕ×ℝ=>err d w.1 β γ w.2) joint (𝓝 0):=by
  have hη:Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have he(a:ℝ)(ha:0<a):Tendsto (fun w:ℕ×ℝ=>w.2^a) joint (𝓝 0):=by
    have hh:ContinuousAt (fun t:ℝ=>t^a) 0:=continuousAt_id.rpow_const (Or.inr ha.le)
    simpa only [Real.zero_rpow ha.ne',Function.comp_def] using hh.tendsto.comp hη
  let K:=C₀ d;let α:=exponent d γ;let p:=2*γ
  have h₁:=(logterm d β K hβ).comp (tendsto_fst:Tendsto Prod.fst joint atTop)
  have h₂:=((he α (exponent_pos d hd γ hγ)).const_mul (K*(coef d*2^α))).div_const α
  have h₃:=((he (1-p) (sub_pos.mpr hγ₁)).const_mul (K*gC d)).div_const (1-p)
  simpa only [err,K,α,p,Function.comp_def,mul_zero,zero_div,zero_add,add_zero] using ((h₁.add h₂).add h₃).add (hη.const_mul (7*K+8))
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ) (hε:0<ε):
  ∀ᶠ w:ℕ×ℝ in joint,Nonempty (Graph w.1 d)→etaLower w.1 401≤w.2→
    |integrated d w.1 c w.2|<ε:=by
  filter_upwards [bound d c β γ hd hc hc₁ hβ hβc hγ hγβ,(error_vanish d β γ hd hβ hγ (by linarith only [hc₁,hβc,hγβ])).eventually_lt_const hε] with w hh hw
  intro hg ht
  have hz:0 ≤ integrated d w.1 c w.2:=intervalIntegral.integral_nonneg ht (fun η _=>mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg (fun _ _=>by split <;> positivity)))
  rw [abs_of_nonneg hz];exact (hh hg ht).trans_lt hw
#print axioms bound
#print axioms error_vanish
#print axioms actual
end Vu.DefectActualAnnealedTraceIntegral
