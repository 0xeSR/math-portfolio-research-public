import scripts.DefectActualWardLeadingRelease
import scripts.DefectActualTraceOriginalCutoff
import scripts.DefectActualNativeMomentWindow
/-! Remove the temporary source-law predicate from the leading
singular phase term on the actual uniform graph throughout the
original height window. The displayed dominating integral tends to zero. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualTraceWindowEnvelope Vu.DefectUniformGraphEndpoint Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualTraceOriginalCutoff Vu.DefectActualSourceRescaling Vu.DefectActualWardCenterWindow
 Vu.DefectActualWardLeadingRelease Vu.DefectActualNativeMomentWindow Vu.DefectActualTraceScaledPoint
namespace Vu.DefectActualWardReleasedWindow
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem envelope (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ) (hε:0<ε):
   ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
    Nonempty (Graph N d)→lo≤H→(∀η∈Icc lo H,∀F:Graph N d→ℂ,(∀G,‖F G‖≤1)→
       ‖weight N d R (spec N d β η hd) F η-tree N d R F η‖/η≤ledger N d R η+2) ∧
       (∫η in lo..H,ledger N d R η+2)<ε:=by
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfail:=Vu.DefectActualAtHeightFailure.actual d 4 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hβ hβc
  have he:0<ε/2:=by positivity
  filter_upwards [integrated d c β γ hd hc hc₁ hβ hβc hγ hγβ (ε/2) he,hn'.eventually hfail,
    hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),hη'.eventually_lt_const (show 0<ε/4 by positivity)] with w hw hf hn hl hH
  intro N H lo R hG hband
  have hL:1≤Real.log (N:ℝ):=(le_max_left _ _).trans hl
  have hn0:0<N:=by omega
  have hn1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have hn':0<(N:ℝ):=zero_lt_one.trans_le hn1
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  constructor
  · intro η hη F hF;have hpos:=hlo.trans_le hη.1
    obtain ⟨hv,hX⟩:=eligible N d η hd hn0 hL ((le_max_right _ _).trans hl) hη.1
    have hbad:=hf hG η hpos (show Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)≤(param d η).im from by
      rw [show Real.log (N:ℝ)^(400:ℝ)=Real.log (N:ℝ)^400 from Real.rpow_natCast _ 400];exact (div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hX))
    apply (finite N d R (spec N d β η hd) F η hn0 hd hpos hL hη.1 hG hF).trans;apply add_le_add_left
    apply (div_le_div_of_nonneg_right hbad hpos.le).trans;apply (div_le_iff₀ hpos).mpr
    have hpow:(N:ℝ)≤(N:ℝ)^4:=by simpa only [pow_one] using pow_le_pow_right₀ hn1 (by decide:1≤4)
    have hh:1/(N:ℝ)^4≤1/(N:ℝ):=one_div_le_one_div_of_le hn' hpow
    change 2/(N:ℝ)^4≤2*η
    rw [show 2/(N:ℝ)^4=2*(1/(N:ℝ)^4) by ring];exact mul_le_mul_of_nonneg_left (hh.trans hv) (by norm_num)
  · have hi:IntervalIntegrable (ledger N d R) volume lo H:=by
      have h₁:=Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlo hband
      have h₂:IntervalIntegrable (fun η:ℝ=>η⁻¹) volume lo H:=(continuousOn_id.inv₀ (fun η (h:η∈Icc lo H)=>(hlo.trans_le h.1).ne')).intervalIntegrable_of_Icc hband
      exact h₁.add (h₂.const_mul _)
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
    have hx:=hw hG hband;change H<ε/4 at hH;linarith only [hx,hH,hlo]
#print axioms envelope
end Vu.DefectActualWardReleasedWindow
