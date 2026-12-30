import scripts.DefectActualTransportVarianceEnvelope
import scripts.DefectActualAlternateRealProjection
/-! A single positive ordinary-integrable native rate common to the
variance, holomorphic logarithm, alternate phase and bare drift. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualNativeMomentWindow
 Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryRejection Vu.DefectUniformGraphEndpoint
 Vu.DefectActualSourceRescaling Vu.DefectActualTraceIntegralCoefficients Vu.DefectActualVariableRadiusTail
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualNativeVarianceRate Vu.DefectActualTraceOriginalCutoff
 Vu.DefectActualAlternateJetWindow Vu.DefectActualQuadraticTraceIntegral Vu.DefectActualTraceScaledPoint
namespace Vu.DefectActualCommonTransportCost
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def Q (N d:ℕ)(β γ η:ℝ):ℝ:=q d N β γ η
def J (N d R:ℕ)(η:ℝ):ℝ:=1+(N:ℝ)*energy N d R η+stat N d R η
def W (N d R:ℕ)(η:ℝ):ℝ:=Vu.DefectActualWardCenterWindow.ledger N d R η+3
def M (N d R:ℕ)(β γ η:ℝ):ℝ:=Q N d β γ η+J N d R η+W N d R η
theorem positive (N d R:ℕ)(β γ η:ℝ)(hd:3≤d)(hη:0<η)(_hL:0≤Real.log (N:ℝ)):
 0≤Q N d β γ η ∧0≤J N d R η ∧0≤W N d R η:=by
 have hA:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
 have hf:=factor_pos d hd
 have hb:0≤b d N β:=by unfold b Vu.DefectActualHYEnvelopeLimit.band;positivity
 have hd₁:(0:ℝ)≤(d:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast (show 1≤d by omega))
 have hw:0≤coef d*2^(exponent d γ):=by unfold coef;positivity
 have hg:0≤gC d:=by unfold gC Vu.DefectActualCommonStarScale.c₁ Vu.DefectActualCommonStarScale.c₂;positivity
 have he:0≤energy N d R η:=Finset.expect_nonneg (fun _ _=>by split <;> positivity)
 have hs:0≤stat N d R η:=Finset.expect_nonneg (fun _ _=>by unfold Vu.DefectActualQuadraticTraceTail.size;split <;> positivity)
 exact ⟨by unfold Q q Vu.DefectActualTraceIntegratedMajorant.major;positivity,by unfold J;positivity,by unfold W Vu.DefectActualWardCenterWindow.ledger;positivity⟩
theorem dominate (q j w A B C:ℝ)(hq:0≤q)(hj:0≤j)(hw:0≤w)(hA:0≤A)(hB:0≤B)(hC:0≤C):
 A*q+B*j+C*w≤(A+B+C)*(q+j+w):=by
 nlinarith only [mul_nonneg hA hj,mul_nonneg hA hw,mul_nonneg hB hq,mul_nonneg hB hw,mul_nonneg hC hq,mul_nonneg hC hj]
theorem integrable (N d R:ℕ)(β γ lo H:ℝ)(hd:3≤d)(hlo:0<lo)(hband:lo≤H):
 IntervalIntegrable (fun η=>M N d R β γ η) volume lo H:=by
 obtain ⟨iq,_,iw⟩:=Vu.DefectActualTransportVarianceEnvelope.terms N d R β γ 1 1 lo H hd hlo hband
 have iQ:IntervalIntegrable (Q N d β γ) volume lo H:=by simpa only [one_mul,Q] using iq
 have he:=Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlo hband
 have hs:=Vu.DefectActualQuadraticTraceIntegral.integrable N d R lo H hlo hband
 have iJ:IntervalIntegrable (J N d R) volume lo H:=(intervalIntegrable_const.add he).add hs
 have iW:IntervalIntegrable (W N d R) volume lo H:=by
   have hw:IntervalIntegrable (fun η=>Vu.DefectActualWardCenterWindow.ledger N d R η+2+1) volume lo H:=iw.add intervalIntegrable_const
   simpa only [add_assoc,show (2:ℝ)+1=3 by norm_num,W] using hw
 exact (iQ.add iJ).add iW
theorem integral (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ)(hε:0<ε):
 ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→lo≤H→(∫η in lo..H,M N d R β γ η)<ε:=by
 let a:=ε/4;have ha:0<a:=by unfold a;positivity
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 have hh':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
 filter_upwards [Vu.DefectActualAlternateDriftEnvelope.integral d c β γ hd hc hc₁ hβ hβc hγ hγβ 1 1 (by norm_num) (by norm_num) a ha,
    Vu.DefectActualWardReleasedWindow.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ a ha,hh'.eventually_lt_const ha,hn'.eventually (eventually_ge_atTop 2)] with z h₁ h₂ hH hn
 intro N H lo R hG hband;have hlo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (show 1<N by omega)
 have ha₁:=h₁ hG hband;have ha₂:=(h₂ hG hband).2
 have iq:IntervalIntegrable (Q N d β γ) volume lo H:=by simpa only [Q,one_mul] using (Vu.DefectActualTransportVarianceEnvelope.terms N d R β γ 1 1 lo H hd hlo hband).1
 have ij:IntervalIntegrable (J N d R) volume lo H:=(intervalIntegrable_const.add (Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlo hband)).add (Vu.DefectActualQuadraticTraceIntegral.integrable N d R lo H hlo hband)
 have iw:=(Vu.DefectActualTransportVarianceEnvelope.terms N d R β γ 1 1 lo H hd hlo hband).2.2
 have hm:M N d R β γ=(fun η=>Q N d β γ η+J N d R η+(Vu.DefectActualWardCenterWindow.ledger N d R η+2+1)):=by funext η;unfold M W;ring
 rw [hm,intervalIntegral.integral_add (iq.add ij) (iw.add intervalIntegrable_const),intervalIntegral.integral_add iw intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,mul_one]
 simp only [ledger,one_mul] at ha₁
 change (∫η in lo..H,Q N d β γ η+J N d R η)<a at ha₁
 change (∫η in lo..H,Vu.DefectActualWardCenterWindow.ledger N d R η+2)<a at ha₂
 change H<a at hH;unfold a at ha₁ ha₂ hH;linarith only [ha₁,ha₂,hH,hlo,hε]
#print axioms positive
#print axioms dominate
#print axioms integrable
#print axioms integral
end Vu.DefectActualCommonTransportCost
