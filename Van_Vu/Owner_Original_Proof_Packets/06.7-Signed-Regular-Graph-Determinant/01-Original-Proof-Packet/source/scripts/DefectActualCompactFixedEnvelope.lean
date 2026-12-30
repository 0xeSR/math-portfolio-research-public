import scripts.DefectActualTraceWindowEnvelope
noncomputable section
open LocalLaw Filter
open scoped Classical Topology
open Vu.DefectActualHYEnvelopeLimit Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualMarkedTreeReference
 Vu.DefectActualTraceWindowEnvelope
namespace Vu.DefectActualCompactFixedEnvelope
theorem height (d:ℕ) (h:ℝ) (hd:3≤d) (hh:0<h):
 ∀ᶠ N:ℕ in atTop,∀η:ℝ,h≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im:=by
 have hv:Tendsto (fun N:ℕ=>Real.log (N:ℝ)^400/(N:ℝ)) atTop (𝓝 0):=by
   simpa only [Real.rpow_natCast,Real.rpow_one] using ((log_rpow_isLittleO_nat (400:ℕ) 1 zero_lt_one).tendsto_div_nhds_zero)
 have hf:=factor_pos d hd
 filter_upwards [hv.eventually_le_const (div_pos hh hf),eventually_ge_atTop 1] with N hN hn
 intro η hη
 have hn':0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have hh':(param d η).im=η/factor d:=by simp [param,Complex.div_ofReal_im,Complex.mul_im]
 rw [hh',mul_comm]
 exact (div_le_iff₀ hn').mp (hN.trans (div_le_div_of_nonneg_right hη hf.le))
theorem radius (d r:ℕ) (β:ℝ) (hd:3≤d) (hb:0<β):∀ᶠ N:ℕ in atTop,r≤logarithmicRadius β d N:=by
 let q:ℝ:=((d-1:ℕ):ℝ)
 have hq:1<q:=by dsimp [q];exact_mod_cast (show 1<d-1 by omega)
 have hl:=Real.log_pos hq
 have hx:Tendsto (fun N:ℕ=>Real.log (N:ℝ)/Real.log q) atTop atTop:=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl
 filter_upwards [hx.eventually_ge_atTop ((r:ℝ)/β)] with N hN
 apply Nat.le_floor
 have h:=(div_le_iff₀ hb).mp hN
 change (r:ℝ)≤β*Real.log (N:ℝ)/Real.log q
 exact h.trans_eq (by ring)
theorem actual (d:ℕ) (h β t:ℝ) (hd:3≤d) (hh:0<h) (hb:0<β) (ht:0<t):
 ∃r:ℕ,1≤r ∧ ∀ᶠ N:ℕ in atTop,∀η:ℝ,h≤η→
 let ε:=error 12 (sourceUniformLawConstant d) d N (logarithmicRadius β d N) (param d η)
 let E:=err d r η ε
 0≤ε ∧ ε/factor d≤1 ∧ 0≤E ∧ E≤t:=by
 let f:=factor d
 have hf:0<f:=factor_pos d hd
 have hC:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
 have hd':(3:ℝ)≤d:=by exact_mod_cast hd
 let q:ℝ:=((d:ℝ)-1)⁻¹
 have hq:0≤q:=inv_nonneg.mpr (by linarith)
 have hq1:q<1:=by apply (inv_lt_one₀ (by linarith : 0<(d:ℝ)-1)).mpr;linarith
 have v:Tendsto (fun r:ℕ=>referenceRadiusConstant d*q^r/f) atTop (𝓝 0):=by
   simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul (referenceRadiusConstant d)).div_const f
 obtain ⟨r,hr,hrt⟩:=((eventually_ge_atTop 1).and (v.eventually_le_const (half_pos ht))).exists
 refine ⟨r,hr,?_⟩
 have hv:=band_vanish d β hb
 filter_upwards [hv.eventually_le_const (half_pos ht),hv.eventually_le_const zero_lt_one,height d h hd hh,eventually_ge_atTop 1,LocalLaw.eventually_log_ge_nat 1] with N hNb hB1 hX hn hL
 intro η hη ε E
 have hp:0<η:=hh.trans_le hη
 have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hp hf
 have hε:0≤ε:=by
   dsimp only [ε,error];rw [realSourcePaperError_eq_graph 12 d N _ hd _ hz]
   apply mul_nonneg hC;apply scalarScale_nonneg
   exact (graphPaperError_nonnegative 0 d N _ _ hn hz.le).trans (graphPaperError_le_real 0 12 d N _ _ hL hz.le (by norm_num))
 have hR:=ref_pos d hd
 have hx:0≤physicalTransfer d (param d η):=by unfold physicalTransfer;positivity
 have hεb:ε/f≤b d N β:=div_le_div_of_nonneg_right (source_band d N 200 β η _ hd hn hp hC hL (hX η hη)) hf.le
 have ha:=pow_le_pow_left₀ hx (physicalTransfer_le_critical d (param d η)) (2*r)
 have hqeq:((Real.sqrt ((d:ℝ)-1))⁻¹)^(2*r)=q^r:=by
   rw [pow_mul,inv_pow,Real.sq_sqrt (by linarith)]
 rw [hqeq] at ha
 exact ⟨hε,hεb.trans hB1,div_nonneg (add_nonneg hε (mul_nonneg hR (pow_nonneg hx _))) hf.le,by
   change (ε+referenceRadiusConstant d*physicalTransfer d (param d η)^(2*r))/f≤t
   rw [add_div];linarith only [hεb,hNb,(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hR) hf.le).trans hrt]⟩
#print axioms height
#print axioms radius
#print axioms actual
end Vu.DefectActualCompactFixedEnvelope
