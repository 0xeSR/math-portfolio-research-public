import scripts.DefectActualAlternateScaledDrift
/-! Vanishing integrated contribution of the actual physical switched
alternate half-drift. Holds uniformly for arbitrary bounded height- and
graph-dependent marks, at the original log^401/N cutoff. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Topology Classical BigOperators
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualTreeCavityNormalization Vu.DefectActualAlternateScaledDrift
 Vu.DefectActualAlternateJetWindow Vu.DefectActualTraceIntegratedMajorant Vu.DefectActualTraceIntegralCoefficients
 Vu.DefectActualVariableRadiusTail Vu.DefectActualSourceRescaling Vu.DefectUniformGraphEndpoint
 Vu.DefectActualTraceOriginalCutoff
namespace Vu.DefectActualAlternateDriftIntegral
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def upper (d N:ℕ) (β γ H:ℝ):ℝ:=
  let α:=exponent d γ;let p:=2*γ
  b d N β*Real.log (N:ℝ)+(coef d*2^α)*H^α/α+gC d*H^(1-p)/(1-p)+6*H
theorem vanish (d:ℕ) (β γ:ℝ) (hd:3≤d) (hβ:0<β) (hγ:0<γ) (hp:2*γ<1):
    Tendsto (fun w:ℕ×ℝ=>upper d w.1 β γ w.2) joint (𝓝 0):=by
  let α:=exponent d γ;let p:=2*γ
  have hη:Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have he(a:ℝ)(ha:0<a):Tendsto (fun w:ℕ×ℝ=>w.2^a) joint (𝓝 0):=by
    have h:ContinuousAt (fun x:ℝ=>x^a) 0:=continuousAt_id.rpow_const (Or.inr ha.le)
    simpa only [Real.zero_rpow ha.ne',Function.comp_def] using h.tendsto.comp hη
  have hh:=Vu.DefectActualHYEnvelopeLimit.weighted d 200 1 β hβ (by decide)
  simp only [pow_one] at hh
  have hb:Tendsto (fun N:ℕ=>b d N β*Real.log (N:ℝ)) atTop (𝓝 0):=by
    have ht:Tendsto (fun N:ℕ=>(sourceUniformLawConstant d/factor d)*(Real.log (N:ℝ)*Vu.DefectActualHYEnvelopeLimit.band d N 200 β)) atTop (𝓝 0):=by simpa only [mul_zero] using hh.const_mul (sourceUniformLawConstant d/factor d)
    apply ht.congr
    intro N;unfold b;ring
  have h₁:=hb.comp (tendsto_fst:Tendsto Prod.fst joint atTop)
  have h₂:=((he α (exponent_pos d hd γ hγ)).const_mul (coef d*2^α)).div_const α
  have h₃:=((he (1-p) (sub_pos.mpr hp)).const_mul (gC d)).div_const (1-p)
  simpa only [upper,α,p,Function.comp_def,mul_zero,zero_div,zero_add,add_zero] using ((h₁.add h₂).add h₃).add (hη.const_mul 6)
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ) (hε:0<ε):
  ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2
    Nonempty (Graph N d)→etaLower N 401≤H→∀F:ℝ→Graph N d→ℂ,(∀η G,‖F η G‖≤1)→
      (∫η in (etaLower N 401)..H,(N:ℝ)*‖val d N c β γ η hd (F η)‖)<ε:=by
  obtain ⟨C,K,hC,hK,hpt⟩:=Vu.DefectActualAlternateScaledDrift.point d c β γ hd hc hc₁ hβ hβc hγ hγβ
  obtain ⟨p,hp,q',hq,hrow⟩:=eventually_prod_iff.mp hpt
  obtain ⟨H₀,hH₀,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp':2*γ<1:=by linarith only [hc₁,hβc,hγβ]
  have herr:Tendsto (fun w:ℕ×ℝ=>C*upper d w.1 β γ w.2) joint (𝓝 0):=by
    simpa only [mul_zero] using (vanish d β γ hd hβ hγ hp').const_mul C
  have he₂:0<ε/2:=by positivity
  filter_upwards [hn'.eventually hp,hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),
    hη'.eventually_lt_const hH₀,hη'.eventually_le_const zero_lt_one,herr.eventually_lt_const he₂,
    Vu.DefectActualAlternateJetWindow.integrated d c β γ K hd hc hc₁ hβ hβc hγ hγβ hK (ε/2) he₂] with w hpn hn hL hsmall h1 herr' hj
  intro N H hG hband F hF
  let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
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
  have ht:(∫η in lo..H,(N:ℝ)*‖val d N c β γ η hd (F η)‖)≤∫η in lo..H,C*q d N β γ η+ledger N d R K η:=by
    rw [intervalIntegral.integral_of_le hband,intervalIntegral.integral_of_le hband];apply integral_mono_of_nonneg
    · filter_upwards with η;exact mul_nonneg hn₀.le (norm_nonneg _)
    · exact (((hqI.const_mul C).add hjI).1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η h
      obtain ⟨hv,hX⟩:=eligible N d η hd (by omega) hlog₁ hfac h.1.le
      exact hrow hpn (hinc ⟨hlo.trans h.1,h.2.trans_lt hsmall⟩) hG hv hX (F η) (hF η)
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
  rw [intervalIntegral.integral_add (hqI.const_mul C) hjI,intervalIntegral.integral_const_mul C] at ht
  have hJ:=(le_abs_self _).trans_lt (hj hG hband)
  exact ht.trans_lt ((add_lt_add ((mul_le_mul_of_nonneg_left hqm hC).trans_lt herr') hJ).trans_eq (by ring))
#print axioms vanish
#print axioms actual
end Vu.DefectActualAlternateDriftIntegral
