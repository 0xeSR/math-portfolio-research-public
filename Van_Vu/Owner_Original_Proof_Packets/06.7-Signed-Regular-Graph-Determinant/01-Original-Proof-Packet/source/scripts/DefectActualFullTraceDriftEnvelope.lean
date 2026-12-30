import scripts.DefectActualProjectedTraceDrift
import scripts.DefectActualTraceDerivativeRelease
import scripts.DefectActualCubicTransportEnvelope
/-! Actual accepted linear determinant drift minus released physical
center derivative: a continuous vanishing ordinary-integral envelope
on [log^401 N/N,H], with arbitrary bounded graph marks. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualNativeMomentWindow
 Vu.DefectActualWeightedCross Vu.DefectActualDeletedPairComparison Vu.DefectActualLocalStarScale
 Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualTraceOriginalCutoff
 Vu.DefectActualTraceScaledPoint Vu.DefectActualAlternateJetWindow Vu.DefectActualNativeTraceWindow
 Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualBicyclicFlux Vu.DefectActualNativeVarianceRate Vu.DefectActualProjectedTraceDrift
namespace Vu.DefectActualFullTraceDriftEnvelope
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def C (d:ℕ):ℝ:=Vu.DefectActualGuardedTraceDrift.K (B₀ d)
def K (d:ℕ):ℝ:=36*(1+B₀ d)+2*(|kappa d 0|+1)
def bound (N d R:ℕ)(β γ η:ℝ):ℝ:=C d*q d N β γ η+ledger N d R (K d) η
def err (N d R:ℕ)(β γ η:ℝ)(hd:3≤d)(F:Graph N d→ℂ):ℂ:=
 let p:=spec N d β η hd;let q:=admiss R (radius d γ η) p
 masked (guard q) (fun s=>F (graphOf s)*realJ η s)-masked (good R) (fun G=>F G*deriv η G)
theorem constants (d:ℕ)(hd:3≤d):0≤B₀ d ∧0≤C d ∧0≤K d:=by
 have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
 have hf:=factor_pos d hd
 have hb:0≤B₀ d:=by unfold B₀;positivity
 exact ⟨hb,by unfold C Vu.DefectActualGuardedTraceDrift.K;positivity,by unfold K;positivity⟩
set_option maxHeartbeats 1200000 in
theorem point (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
 ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→1/(N:ℝ)≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
 ∀F:Graph N d→ℂ,(∀G,‖F G‖≤1)→(N:ℝ)*‖err N d R β γ η hd F‖≤ bound N d R β γ η:=by
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 have hh':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
 have hk':∀ᶠ η:ℝ in 𝓝 0,|kappa d η| < |kappa d 0| + 1:=(Vu.DefectTransportCoefficient.kappa_continuousAt d 0 hd le_rfl).abs.tendsto.eventually_lt_const (by linarith)
 obtain ⟨hb,hC,hK⟩:=constants d hd
 filter_upwards [Vu.DefectActualNativeMomentLedger.actual d 4 c β γ hd hc hc₁ hβ hβc hγ hγβ,
   hn'.eventually (Vu.DefectActualCubicTransportEnvelope.scale d c β γ hd hc.le hc₁ hγ.le),
   hn'.eventually (Vu.DefectActualAtHeightFailure.actual d 4 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hβ hβc),hh'.eventually hk'] with w hw hz hf hk
 intro N η R hG hv hX F hF
 obtain ⟨hn,hη,h1,_,hR,_,_,hβ₀,_,hcap₀,_⟩:=hw hG hv hX
 let P:=spec N d β η hd;let r:=radius d γ η;let q':=admiss R r P;let B:=B₀ d
 have hcap(G:Graph N d)(h:Ω R P G)(i j:Fin N):‖resolvent G η i j‖≤B:=(literal_global G hd η hη 12 (sourceUniformLawConstant d) (logarithmicRadius β d N) R hR h.1 h.2 i j).trans hcap₀
 let a:=masked (guard q') (fun s=>F (graphOf s)*realJ η s)
 let b:=masked (Ω R P) (fun G=>F G*deriv η G)
 let e:=masked (good R) (fun G=>F G*deriv η G)
 have hp:=Vu.DefectActualProjectedTraceDrift.finite R η γ B hn hd hη h1 hb hG P F hF hcap
 have hn':0<(N:ℝ):=by exact_mod_cast hn
 have hfail:=hf hG η hη (by rw [show Real.log (N:ℝ)^(400:ℝ)=Real.log (N:ℝ)^400 from Real.rpow_natCast _ 400];exact (div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hX))
 have hr:=Vu.DefectActualTraceDerivativeRelease.finite N d R P F η hn hd hη hv hF hfail
 change (N:ℝ)*‖e-b‖≤_ at hr;rw [norm_sub_rev] at hr
 have ht:=dist_triangle a b e;simp only [dist_eq_norm] at ht
 have hscale:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hβ₀ hn'.le).trans (hz hG η hv h1)) hC
 change (N:ℝ)*‖a-b‖≤_ at hp;change (N:ℝ)*‖a-e‖≤_;unfold bound ledger K
 have he:0≤energy N d R η:=Finset.expect_nonneg (fun _ _=>by split <;> positivity)
 have hs:0≤Vu.DefectActualQuadraticTraceIntegral.stat N d R η:=Finset.expect_nonneg (fun _ _=>by unfold Vu.DefectActualQuadraticTraceTail.size;split <;> positivity)
 have hE:=mul_nonneg hn'.le he
 have hk₀:=abs_nonneg (kappa d 0)
 change (N:ℝ)*‖a-b‖≤(N:ℝ)*C d*β₀ R γ η P+4*(N:ℝ)*energy N d R η+32*(1+B₀ d+Vu.DefectActualQuadraticTraceIntegral.stat N d R η) at hp
 change C d*((N:ℝ)*β₀ R γ η P)≤C d*q d N β γ η at hscale
 nlinarith only [mul_le_mul_of_nonneg_left ht hn'.le,hp,hr,hscale,hk.le,hb,hE,hs,hk₀,mul_nonneg hb hE,mul_nonneg hb hs,mul_nonneg hk₀ hE,mul_nonneg hk₀ hs]
theorem envelope (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ)(hε:0<ε):
 ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→lo≤H→(∀η∈Icc lo H,∀F:Graph N d→ℂ,(∀G,‖F G‖≤1)→(N:ℝ)*‖err N d R β γ η hd F‖≤ bound N d R β γ η) ∧ (∫η in lo..H,bound N d R β γ η)<ε:=by
 obtain ⟨p,hp,q',hq,hrow⟩:=eventually_prod_iff.mp (point d c β γ hd hc hc₁ hβ hβc hγ hγβ)
 obtain ⟨H₀,hH₀,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hq
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 have hh':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
 have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 obtain ⟨_,hC,hK⟩:=constants d hd
 filter_upwards [hn'.eventually hp,hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),hh'.eventually_lt_const hH₀,
   Vu.DefectActualAlternateDriftEnvelope.integral d c β γ hd hc hc₁ hβ hβc hγ hγβ (C d) (K d) hC hK ε hε] with w hp' hn hL hH hi
 intro N H lo R hG hband;refine ⟨?_,hi hG hband⟩
 intro η hη F hF;have hlo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (show 1<N by omega)
 obtain ⟨hv,hX⟩:=eligible N d η hd (by omega) ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL) hη.1
 exact hrow hp' (hinc ⟨hlo.trans_le hη.1,hη.2.trans_lt hH⟩) hG hv hX F hF
#print axioms constants
#print axioms point
#print axioms envelope
end Vu.DefectActualFullTraceDriftEnvelope
