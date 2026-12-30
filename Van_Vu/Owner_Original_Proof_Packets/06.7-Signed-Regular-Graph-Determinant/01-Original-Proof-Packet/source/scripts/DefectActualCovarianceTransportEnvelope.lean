import scripts.DefectActualCovarianceNativeWindow
/-! All physical off-diagonal supports at once with an explicitly integrable
dominating function for their complex covariance errors. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualNativeTraceWindow Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualTraceOriginalCutoff
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceScaledPoint Vu.DefectActualQuadraticTraceIntegral
 Vu.DefectActualNativeVarianceRate Vu.DefectActualSourceRescaling Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualCovarianceTransportEnvelope
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def major (N d R:ℕ) (β γ C η:ℝ):ℝ:=C*q d N β γ η+Vu.DefectActualAlternateJetWindow.ledger N d R (48*(1+B₀ d)) η
theorem envelope (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃C:ℝ,0≤C ∧∀ε:ℝ,0<ε→∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
   Nonempty (Graph N d)→lo≤H→(∀η∈Icc lo H,∀(u:ℝ)(sb:Bool)(i j k t:Fin 4),|u|≤1→i≠j→k≠t→
     ‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η u hd sb i j k t‖ ≤ major N d R β γ C η) ∧
     (∫η in lo..H,major N d R β γ C η)<ε:=by
  obtain ⟨C,hC,hw⟩:=Vu.DefectActualCovarianceNativeWindow.point d c β γ hd hc hc₁ hβ hβc hγ hγβ
  refine ⟨C,hC,?_⟩;intro ε hε
  obtain ⟨p,hp,q',hq,hrow⟩:=eventually_prod_iff.mp hw
  obtain ⟨H₀,hH₀,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRef:0 ≤ finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hf:=factor_pos d hd
  have hB:0≤B₀ d:=by unfold B₀;positivity
  filter_upwards [hn'.eventually hp,hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),
    hη'.eventually_lt_const hH₀, Vu.DefectActualAlternateDriftEnvelope.integral d c β γ hd hc hc₁ hβ hβc hγ hγβ C (48*(1+B₀ d)) hC (by positivity) ε hε] with w hpn hN hlogn hsmall hj
  intro N H lo R hG hband
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  refine ⟨?_,hj hG hband⟩
  intro η hη u sb i j k t hu hij hkt
  obtain ⟨hv,hX⟩:=eligible N d η hd (by omega) ((le_max_left _ _).trans hlogn) ((le_max_right _ _).trans hlogn) hη.1
  apply (hrow hpn (hinc ⟨hlo.trans_le hη.1,hη.2.trans_lt hsmall⟩) hG hv hX u sb i j k t hu hij hkt).trans
  unfold Vu.DefectActualCovarianceNativeWindow.ledger major Vu.DefectActualAlternateJetWindow.ledger
  apply add_le_add_left
  have he:0≤energy N d R η:=Finset.expect_nonneg (fun _ _=>by split <;> positivity)
  have hs:0≤stat N d R η:=Finset.expect_nonneg (fun _ _=>by unfold Vu.DefectActualQuadraticTraceTail.size;split <;> positivity)
  nlinarith only [he,hs,mul_nonneg hB hs,mul_nonneg (Nat.cast_nonneg N) he,mul_nonneg hB (mul_nonneg (Nat.cast_nonneg N) he)]
#print axioms envelope
end Vu.DefectActualCovarianceTransportEnvelope
