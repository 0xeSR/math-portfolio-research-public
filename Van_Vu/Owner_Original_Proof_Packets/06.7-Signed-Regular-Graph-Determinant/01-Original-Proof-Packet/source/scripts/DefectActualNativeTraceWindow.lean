import scripts.DefectActualTraceWindowScores
import scripts.DefectActualTraceSmallRadius
import scripts.DefectActualTraceWindowEnvelope
/-! Unconditional in-window bound for the genuine trace, uniformly in both
parameters. Only defining conditions of the elementary mesoscopic window
remain. No probabilistic or small-error premises. -/
noncomputable section
open LocalLaw Filter
open scoped Classical Topology BigOperators
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualFirstRootAverage Vu.DefectActualUniformStarScales Vu.DefectActualNativeVarianceRate
 Vu.DefectActualLocalStarScale Vu.DefectActualBicyclicFlux Vu.DefectActualTraceWindowEnvelope
namespace Vu.DefectActualNativeTraceWindow
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def B₀ (d:ℕ):ℝ:=1+finiteReferenceConstant d/Vu.DefectActualSourceRescaling.factor d
def C₀ (d:ℕ):ℝ:=Vu.DefectActualTraceScalarRate.C (B₀ d) (|Cw d (B₀ d) (Vu.DefectActualTraceWindowScores.F d)|) (Vu.DefectActualTraceWindowScores.k d)
set_option maxHeartbeats 1300000 in
theorem actual (d D:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    let x:=normalized N η;let v:=1/(N:ℝ)
    Nonempty (Graph N d)→v≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
    (𝔼 G:Graph N d,(if good R G then ‖Vu.DefectActualEdgeResolventMoments.signal G η-center d η‖^2 else 0))≤
        C₀ d*(U d N β γ η*x+(b d N β+v)*(x+exc N d D R γ η)+v^2)+(1/η+1)^2*(2/(N:ℝ)^D):=by
  let hN':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  let hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  have hnat:=Vu.DefectActualNativeTraceRate.actual d D 12 400 c β γ (B₀ d) (Vu.DefectActualTraceWindowScores.k d) hd (by norm_num) (by norm_num) hc hc₁ hβ hβc
  have hs:∀ᶠ w:ℕ×ℝ in joint,Vu.DefectActualTraceWindowScores.scores d (t d w.1 β γ w.2):=(t_vanish d β γ hd hβ hγ).eventually (Vu.DefectActualTraceWindowScores.small d hd)
  filter_upwards [hN'.eventually hnat,hN'.eventually (eventually_ge_atTop 1),hN'.eventually (LocalLaw.eventually_log_ge_nat 1),hs,
    (hη'.mono_right nhdsWithin_le_nhds).eventually (Vu.DefectActualTraceWindowScores.height d hd),
    hη'.eventually (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y),(hη'.mono_right nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1),
    (hη'.eventually (Vu.DefectActualTraceSmallRadius.radius_pos d γ hd hγ)),hN'.eventually (Vu.DefectActualHYRadiusWindow.eventual_margin d β c hd hβ hβc)] with w hw hN hL hs hh hη h1 hr₁ hR
  intro N η R x v hG hvη hX
  let l:=logarithmicRadius β d N;let r:=radius d γ η
  let ε:=error 12 (sourceUniformLawConstant d) d N l (param d η);let E:=err d r η ε
  let fac:=Vu.DefectActualSourceRescaling.factor d;let e:=ε/fac;let B:=(ε+finiteReferenceConstant d)/fac
  let K₀:=Vu.DefectActualTraceWindowScores.k d;let L:=loss_j 1 (center d η) E;let κ:=kappa d L
  have hn:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
  have hfac:0<fac:=factor_pos d hd
  have hx:0≤x:=by dsimp only [x,normalized];positivity
  have hv:0≤v:=by dsimp only [v];positivity
  have hx₁:x≤1:=by
    have hh:=((div_le_iff₀ hn).mp hvη)
    apply (inv_le_one₀ (mul_pos hn hη)).mpr;linarith only [hh]
  have hEnv:=envelopes d N β γ η hd hN hη h1 hγ.le hL hX
  obtain ⟨he,hE,heB,hEU,hBU⟩:=hEnv
  have htec:e≤t d N β γ η:=heB.trans (hBU.trans (le_add_of_nonneg_right hv))
  have htE:E≤t d N β γ η:=hEU.trans (le_add_of_nonneg_right hv)
  have htN:v≤t d N β γ η:=le_add_of_nonneg_left (hE.trans hEU)
  have hg:=Vu.DefectActualTraceWindowScores.conditions N d η E e (t d N β γ η) hd hη h1 he hE htec htE htN hs hh.1 hh.2
  obtain ⟨hL₁,hκ₁,he₁,hhm,hL₀,hcL,hκ₀,hcκ,hm,hδ,hg2,hF,hnₚ,hcur⟩:=hg
  have hB:0≤B:=by
    have hε:0≤ε:=by
      have hh:=mul_nonneg he hfac.le
      change 0≤(ε/fac)*fac at hh
      simpa only [div_mul_cancel₀ _ hfac.ne'] using hh
    have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
    exact div_nonneg (add_nonneg hε hRef) hfac.le
  have hbb:B≤B₀ d:=by unfold B B₀;rw [add_div];exact add_le_add_right he₁ _
  have hr:=Vu.DefectActualHYRadiusWindow.radii d N γ β η hd (by omega) hγ.le hγβ hvη h1
  have hz:Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)≤(param d η).im:=by
    rw [show (400:ℝ)=(400:ℕ) by norm_num,Real.rpow_natCast];exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hX)
  have ht:=hw hG η hη h1 hz hbb hx₁ hL₁ hκ₁ he₁ (Vu.DefectActualTraceWindowScores.k_pos d hd) hh.1 hr hR hr₁
    hE hhm hL₀ hcL hκ₀ hcκ hm hB hδ hg2 hF he hnₚ hcur
  apply ht.trans
  have hb₀:0≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
  have ho:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True)
  have hj:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg N d 1 R (fun _=>True)
  have hexc:0≤exc N d D R γ η:=add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))) (mul_nonneg (by norm_num) hb₀)) ho) hj
  have hB₀:0≤B₀ d:=hB.trans hbb
  have hc₀:0≤C₀ d:=by unfold C₀ Vu.DefectActualTraceScalarRate.C Vu.DefectActualTraceScalarRate.innerC Vu.DefectActualSharpTraceLedger.constant;positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_right hEU hx) (mul_le_mul_of_nonneg_right (add_le_add_right heB v) (add_nonneg hx hexc))) _) hc₀) _
#print axioms actual
end Vu.DefectActualNativeTraceWindow
