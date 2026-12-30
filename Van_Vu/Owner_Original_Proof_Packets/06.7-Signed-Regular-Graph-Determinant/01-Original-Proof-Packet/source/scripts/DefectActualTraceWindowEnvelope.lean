import scripts.DefectActualHYRadiusWindow
import LocalLaw.SourceUniformNominalReduction
/-! Native source scales and radius admit a simultaneous N-large, eta-small
bounded deterministic envelope. -/
noncomputable section
open LocalLaw Filter
open scoped Classical Topology
open Vu.DefectActualHYEnvelopeLimit Vu.DefectActualVariableRadiusTail Vu.DefectActualLocalStarScale
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualLiteralSourceCaps Vu.DefectActualMarkedTreeReference
namespace Vu.DefectActualTraceWindowEnvelope
abbrev joint:Filter (ℕ×ℝ):=atTop ×ˢ 𝓝[>] (0:ℝ)
def b (d N:ℕ) (β:ℝ):ℝ:=sourceUniformLawConstant d*band d N 200 β/factor d
def coef (d:ℕ):ℝ:=|referenceRadiusConstant d| *((d:ℝ)-1)/factor d
def U (d N:ℕ) (β γ η:ℝ):ℝ:=b d N β+coef d*(2*η)^(exponent d γ)
def t (d N:ℕ) (β γ η:ℝ):ℝ:=U d N β γ η+1/(N:ℝ)
theorem band_vanish (d:ℕ) (β:ℝ) (hβ:0<β):Tendsto (fun N:ℕ=>b d N β) atTop (𝓝 0):=by
  have h:Tendsto (fun N:ℕ=>band d N 200 β) atTop (𝓝 0):=by simpa using weighted d 200 0 β hβ (by decide)
  simpa [b] using (h.const_mul (sourceUniformLawConstant d)).div_const (factor d)
theorem t_vanish (d:ℕ) (β γ:ℝ) (hd:3≤d) (hβ:0<β) (hγ:0<γ):Tendsto (fun w:ℕ×ℝ=>t d w.1 β γ w.2) joint (𝓝 0):=by
  have hc:ContinuousAt (fun η:ℝ=>(2*η)^(exponent d γ)) 0:=
    (show ContinuousAt (fun η:ℝ=>2*η) 0 by fun_prop).rpow_const (Or.inr (exponent_pos d hd γ hγ).le)
  have hx:Tendsto (fun w:ℕ×ℝ=>(2*w.2)^(exponent d γ)) joint (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,Real.zero_rpow (exponent_pos d hd γ hγ).ne'] using (hc.tendsto.mono_left nhdsWithin_le_nhds).comp (tendsto_snd : Tendsto Prod.snd joint (𝓝[>] (0:ℝ)))
  have hv:Tendsto (fun w:ℕ×ℝ=>1/(w.1:ℝ)) joint (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_fst:Tendsto Prod.fst joint atTop)
  simpa only [t,U,Function.comp_def,mul_zero,zero_add,add_zero] using (((band_vanish d β hβ).comp (tendsto_fst:Tendsto Prod.fst joint atTop)).add (hx.const_mul (coef d))).add hv
theorem ref_pos (d:ℕ) (hd:3≤d):0≤referenceRadiusConstant d:=by
  have hd':(3:ℝ)≤d:=by exact_mod_cast hd
  have hq:0<(d:ℝ)-1:=by linarith
  have h₀:0≤finiteExtraReferenceConstant d:=zero_le_one.trans (finiteExtraReferenceConstant_ge_one d hd)
  unfold referenceRadiusConstant DeficientGraph.localizationExceptionalMass;positivity
theorem envelopes (d N:ℕ) (β γ η:ℝ) (hd:3≤d) (hN:1≤N) (hη:0<η) (h1:η≤1) (hγ:0≤γ) (hL:1≤Real.log (N:ℝ))
  (hX:Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im):
  let ε:=error 12 (sourceUniformLawConstant d) d N (logarithmicRadius β d N) (param d η)
  let E:=err d (radius d γ η) η ε
  0≤ε/factor d ∧ 0≤E ∧ ε/factor d≤b d N β ∧ E≤U d N β γ η ∧ b d N β≤U d N β γ η:=by
  intro ε E
  have hC:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  have hfac:=factor_pos d hd
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη hfac
  have hε:0≤ε:=by
    dsimp only [ε,error];rw [realSourcePaperError_eq_graph 12 d N _ hd _ hz]
    apply mul_nonneg hC;apply scalarScale_nonneg
    exact (graphPaperError_nonnegative 0 d N _ _ hN hz.le).trans (graphPaperError_le_real 0 12 d N _ _ hL hz.le (by norm_num))
  have hR:=ref_pos d hd
  have hq:0≤(d:ℝ)-1:=by
    have aa:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith only [aa]
  have htr:0≤physicalTransfer d (param d η):=by unfold physicalTransfer;positivity
  have hE:0≤E:=div_nonneg (add_nonneg hε (mul_nonneg hR (pow_nonneg htr _))) hfac.le
  have he:=source_band d N 200 β η (sourceUniformLawConstant d) hd hN hη hC hL hX
  have hu:=common_bound d N 200 β γ η (sourceUniformLawConstant d) hd hN hη h1 hγ hC hL hX
  have hcoef:0≤coef d:=by unfold coef;positivity
  exact ⟨div_nonneg hε hfac.le,hE,div_le_div_of_nonneg_right he hfac.le,hu.trans_eq (by unfold U b coef;ring),le_add_of_nonneg_right (mul_nonneg hcoef (Real.rpow_nonneg (by positivity) _))⟩
#print axioms t_vanish
#print axioms envelopes
end Vu.DefectActualTraceWindowEnvelope
