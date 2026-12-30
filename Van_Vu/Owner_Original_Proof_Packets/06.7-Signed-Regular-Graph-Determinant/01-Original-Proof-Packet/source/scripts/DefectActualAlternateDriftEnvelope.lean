import scripts.DefectActualAlternateDriftIntegral
/-! Nonvacuous upper bound for arbitrary height marks: the explicit
continuous-in-positive-height envelope itself has vanishing ordinary
integral. This conclusion does not rely on measurability of the mark. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Topology Classical BigOperators
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualTreeCavityNormalization Vu.DefectActualAlternateScaledDrift
 Vu.DefectActualAlternateJetWindow Vu.DefectActualTraceIntegratedMajorant Vu.DefectActualTraceIntegralCoefficients
 Vu.DefectActualVariableRadiusTail Vu.DefectActualSourceRescaling Vu.DefectUniformGraphEndpoint
 Vu.DefectActualTraceOriginalCutoff
open Vu.DefectActualAlternateDriftIntegral
namespace Vu.DefectActualAlternateDriftEnvelope
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem integral (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (C K:ℝ) (hC:0≤C) (hK:0≤K) (ε:ℝ) (hε:0<ε):
  ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let R:=logarithmicRadius (c/4) d N
    Nonempty (Graph N d)→etaLower N 401≤H→
      (∫η in (etaLower N 401)..H,C*q d N β γ η+ledger N d R K η)<ε:=by
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp':2*γ<1:=by linarith only [hc₁,hβc,hγβ]
  have herr:Tendsto (fun w:ℕ×ℝ=>C*upper d w.1 β γ w.2) joint (𝓝 0):=by
    simpa only [mul_zero] using (vanish d β γ hd hβ hγ hp').const_mul C
  have he₂:0<ε/2:=by positivity
  filter_upwards [hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),
    hη'.eventually_le_const zero_lt_one,herr.eventually_lt_const he₂,
    Vu.DefectActualAlternateJetWindow.integrated d c β γ K hd hc hc₁ hβ hβc hγ hγβ hK (ε/2) he₂] with w hn hL h1 herr' hj
  intro N H R hG hband
  let lo:=etaLower N 401
  have hn₀:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  have hlog₁:1≤Real.log (N:ℝ):=(le_max_left _ _).trans hL
  have hfac:factor d≤Real.log (N:ℝ):=(le_max_right _ _).trans hL
  have hL₀:1/(N:ℝ)≤lo:=(eligible N d lo hd (by omega) hlog₁ hfac le_rfl).1
  have hqcon:ContinuousOn (q d N β γ) (Icc lo H):=by
    have hh:(∀a:ℝ,ContinuousOn (fun η:ℝ=>η^a) (Icc lo H)):=fun a=>continuousOn_id.rpow_const (fun η h=>Or.inl (hlo.trans_le h.1).ne')
    have hI:ContinuousOn (fun η:ℝ=>η⁻¹) (Icc lo H):=continuousOn_id.inv₀ (fun η h=>(hlo.trans_le h.1).ne')
    exact ((continuousOn_const.mul hI).add (continuousOn_const.mul (hh _))).add (continuousOn_const.mul (hh _)) |>.add continuousOn_const
  have hqI:IntervalIntegrable (q d N β γ) volume lo H:=hqcon.intervalIntegrable_of_Icc hband
  have heI:=Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlo hband
  have hsI:IntervalIntegrable (Vu.DefectActualQuadraticTraceIntegral.stat N d R) volume lo H:=by
    apply ContinuousOn.intervalIntegrable_of_Icc hband
    intro x hx;exact (Vu.DefectActualQuadraticTraceIntegral.continuous N d R x (hlo.trans_le hx.1)).continuousWithinAt
  have h₀I:IntervalIntegrable (fun _:ℝ=>(1:ℝ)) volume lo H:=intervalIntegrable_const
  have hjI:IntervalIntegrable (ledger N d R K) volume lo H:=((h₀I.add heI).add hsI).const_mul K
  have hA:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  have hf:=factor_pos d hd
  have hb:0≤b d N β:=by unfold b Vu.DefectActualHYEnvelopeLimit.band;positivity
  have hd₁:(0:ℝ)≤(d:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast (show 1≤d by omega))
  have hw:0≤coef d*2^(exponent d γ):=by unfold coef;positivity
  have hg:0≤gC d:=by unfold gC Vu.DefectActualCommonStarScale.c₁ Vu.DefectActualCommonStarScale.c₂;positivity
  have hqm:(∫η in lo..H,q d N β γ η)≤upper d N β γ H:=by
    apply mono (q d N β γ) (b d N β) (coef d*2^(exponent d γ)) (gC d) 6 (exponent d γ) (2*γ) lo H N hlo hband hL₀ h1 hn₀ hb hw hg (by norm_num) (exponent_pos d hd γ hγ) hp'
    · intro η h;have hη:=hlo.trans_le h.1;unfold q major;positivity
    · intro η _;exact le_rfl
  rw [intervalIntegral.integral_add (hqI.const_mul C) hjI,intervalIntegral.integral_const_mul C]
  have hJ:=(le_abs_self _).trans_lt (hj hG hband)
  exact (add_lt_add ((mul_le_mul_of_nonneg_left hqm hC).trans_lt herr') hJ).trans_eq (by ring)
#print axioms integral
end Vu.DefectActualAlternateDriftEnvelope
