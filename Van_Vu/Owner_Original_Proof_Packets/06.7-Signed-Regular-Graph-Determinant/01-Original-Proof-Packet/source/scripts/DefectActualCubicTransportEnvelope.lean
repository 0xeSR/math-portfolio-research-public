import scripts.DefectActualCubicMomentWindow
import scripts.DefectActualAlternateDriftEnvelope
/-! Whole-window simultaneous control, suitable for direct use inside
the differentiable characteristic equation. The envelope itself, not
a possibly nonmeasurable mask, has vanishing integral. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped BigOperators Classical Topology
open Vu.DefectActualCubicMomentWindow Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift
 Vu.DefectActualTraceOriginalCutoff Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualNativeVarianceRate Vu.DefectUniformGraphEndpoint Vu.DefectActualTraceIntegralCoefficients
 Vu.DefectActualVariableRadiusTail Vu.DefectActualUniformStarScales
namespace Vu.DefectActualCubicTransportEnvelope
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem scale (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0≤c) (hc₁:c<1) (hγ:0≤γ):
  ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→∀η:ℝ,1/(N:ℝ)≤η→η≤1→
     (N:ℝ)*(U d N β γ η*normalized N η+exc N d 4 (logarithmicRadius (c/4) d N) γ η)≤q d N β γ η:=by
  filter_upwards [exc_bound d c γ hd hc hc₁ hγ,eventually_ge_atTop 1] with N hz hN
  intro hG η hv h1
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hη:0<η:=(one_div_pos.mpr hn).trans_le hv
  have hrat:(N:ℝ)*(U d N β γ η*normalized N η)=b d N β*η⁻¹+coef d*2^(exponent d γ)*η^(exponent d γ-1):=by
    unfold U normalized;rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hη.le,Real.rpow_sub_one hη.ne'];field_simp [hn.ne',hη.ne'];ring
  rw [mul_add,hrat];unfold q Vu.DefectActualTraceIntegratedMajorant.major
  have ht:=hz hG η hv h1;rw [neg_mul] at ht;linarith only [ht]
theorem envelope (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃K:ℝ,0≤K ∧∀ε:ℝ,0<ε→∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
   Nonempty (Graph N d)→lo≤H→(∀η∈Icc lo H,∀b:Bool,(N:ℝ)*avg b N d R β γ η hd≤K*q d N β γ η) ∧
      (∫η in lo..H,K*q d N β γ η)<ε:=by
  obtain ⟨K,hK,hw⟩:=Vu.DefectActualCubicMomentWindow.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ
  refine ⟨K,hK,?_⟩;intro ε hε
  obtain ⟨p,hp,q',hq,hrow⟩:=eventually_prod_iff.mp hw
  obtain ⟨H₀,hH₀,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn'.eventually hp,hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),
    hη'.eventually_lt_const hH₀,hη'.eventually_le_const zero_lt_one,hn'.eventually (scale d c β γ hd hc.le hc₁ hγ.le),
    Vu.DefectActualAlternateDriftEnvelope.integral d c β γ hd hc hc₁ hβ hβc hγ hγβ K 0 hK le_rfl ε hε] with w hpn hN hlogn hsmall h1 hs hj
  intro N H lo R hG hband
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  refine ⟨?_,by simpa only [Vu.DefectActualAlternateJetWindow.ledger,zero_mul,add_zero] using hj hG hband⟩
  intro η hη b
  obtain ⟨hv,hX⟩:=eligible N d η hd (by omega) ((le_max_left _ _).trans hlogn) ((le_max_right _ _).trans hlogn) hη.1
  have ht:=hrow hpn (hinc ⟨hlo.trans_le hη.1,hη.2.trans_lt hsmall⟩) hG hv hX b
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)).trans
  rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (hs hG η hv (hη.2.trans h1)) hK
#print axioms scale
#print axioms envelope
end Vu.DefectActualCubicTransportEnvelope
