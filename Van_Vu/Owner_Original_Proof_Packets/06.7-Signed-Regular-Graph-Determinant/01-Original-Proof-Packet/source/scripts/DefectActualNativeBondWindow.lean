import scripts.DefectActualBondBudgetAverage
/-! Native event mean of the genuine graphwise squared deleted-bond
average. Uniformly through the polylog/N scale, no probabilistic
estimates or inverse-tail input remain. -/
noncomputable section
open LocalLaw Filter Matrix
open scoped Classical Topology BigOperators
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualSourceRescaling Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualFirstRootAverage Vu.DefectActualUniformStarScales Vu.DefectActualNativeVarianceRate
 Vu.DefectActualLocalStarScale Vu.DefectActualBicyclicFlux Vu.DefectActualTraceWindowEnvelope
 Vu.DefectActualNativeTraceWindow Vu.DefectActualNativeMomentWindow Vu.DefectActualBondBudgetAverage
namespace Vu.DefectActualNativeBondWindow
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def C (d:ℕ):ℝ:=8*(8*|Cw₀ d|+128*|Co (B₀ d)|+25*(B₀ d+1)^2)
set_option maxHeartbeats 1600000 in
theorem actual (d D:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    let x:=normalized N η;let v:=1/(N:ℝ);let P:=spec N d β η hd
    Nonempty (Graph N d)→v≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
    score N d R (radius d γ η) η P≤200*Vu.DefectActualTraceScaledPoint.energy N d R η+
        C d*(U d N β γ η*x+exc N d D R γ η):=by
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  have hsm:∀ᶠ w:ℕ×ℝ in joint,t d w.1 β γ w.2≤1/16:=(t_vanish d β γ hd hβ hγ).eventually_le_const (by norm_num)
  filter_upwards [Vu.DefectActualNativeMomentWindow.actual d D c β γ hd hc hc₁ hβ hβc hγ hγβ,hsm,
     hn'.eventually (eventually_ge_atTop 1),hn'.eventually (LocalLaw.eventually_log_ge_nat 1),
     hn'.eventually (Vu.DefectActualHYRadiusWindow.eventual_margin d β c hd hβ hβc),
     hη'.eventually (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y),(hη'.mono_right nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1)] with w hw hs hN hL hR hη h1
  intro N η R x v P hG hvη hX
  let r:=radius d γ η;let l:=logarithmicRadius β d N;let C₁:=sourceUniformLawConstant d
  let ε:=error 12 C₁ d N l (param d η);let E:=err d r η ε;let B:=(ε+finiteReferenceConstant d)/factor d
  have hr:=Vu.DefectActualHYRadiusWindow.radii d N γ β η hd (by omega) hγ.le hγβ hvη h1
  have hf:=factor_pos d hd
  have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hx:0≤x:=by dsimp only [x,normalized];positivity
  have hv:0≤v:=by dsimp only [v];positivity
  obtain ⟨he,hE,heB,hEU,hBU⟩:=envelopes d N β γ η hd hN hη h1 hγ.le hL hX
  have hut:U d N β γ η≤t d N β γ η:=le_add_of_nonneg_right hv
  have hE1:E≤1/16:=hEU.trans (hut.trans hs)
  have hbb:B≤B₀ d:=by unfold B B₀;rw [add_div];apply add_le_add_right;linarith only [heB,hBU,hut,hs]
  have hB:0≤B:=by unfold B;rw [add_div];exact add_nonneg he (div_nonneg hRef hf.le)
  have hEsq:E^2≤E:=by nlinarith only [mul_nonneg hE (show 0≤1-E by linarith only [hE1])]
  let bad:=Vu.DefectActualCommonStarScale.bad N d 1 γ η;let W:=exc N d D R γ η
  have hb:0≤bad:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
  have hbad:bad≤W:=by
    have h₁:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True)
    have h₂:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg N d 1 R (fun _=>True)
    have h₃:0≤2/(N:ℝ)^D:=by positivity
    change bad≤2*(2/(N:ℝ)^D)+2*bad+_+_
    linarith only [hb,h₁,h₂,h₃]
  have hW:0≤W:=hb.trans hbad
  let S:=U d N β γ η*x+W
  have hWS:W≤S:=le_add_of_nonneg_left (mul_nonneg (hE.trans hEU) hx)
  have hgain:E^2*(x+W)≤S:=by
    rw [mul_add];exact add_le_add (mul_le_mul_of_nonneg_right (hEsq.trans hEU) hx) ((mul_le_mul_of_nonneg_right (show E^2≤1 by linarith only [hEsq,hE1]) hW).trans_eq (one_mul _))
  have h:=Vu.DefectActualBondBudgetAverage.actual N d l R η γ 12 C₁ hd (by omega) hη h1 hr hR hE hE1
  obtain ⟨hOld,hOwn⟩:=hw hG hvη hX
  have hOld'(i j:Vu.DefectActualPairedEntryCap.I 1):E^2*old N d R η P i j≤|Cw₀ d| *S:=by
    apply (mul_le_mul_of_nonneg_left (hOld i j) (sq_nonneg E)).trans
    rw [mul_left_comm];exact mul_le_mul (le_abs_self _) hgain (mul_nonneg (sq_nonneg _) (add_nonneg hx hW)) (abs_nonneg _)
  have hOwn':E^2*(𝔼 G:Graph N d,Vu.DefectActualEnsembleFirstVariance.edgeScore G η P R)≤|Co (B₀ d)| *S:=by
    apply (mul_le_mul_of_nonneg_left hOwn (sq_nonneg E)).trans
    rw [mul_left_comm];exact mul_le_mul (le_abs_self _) hgain (mul_nonneg (sq_nonneg _) (add_nonneg hx hW)) (abs_nonneg _)
  have hbad':(B+1)^2*bad≤(B₀ d+1)^2*S:=mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hbb 1) 2) (hbad.trans hWS) hb (sq_nonneg _)
  apply h.trans
  dsimp only [C]
  have h₁:=hOld' (0,true) (0,true);have h₂:=hOld' (0,false) (0,true)
  change 8*(25*Vu.DefectActualTraceScaledPoint.energy N d R η+
     (4*E^2*(old N d R η P (0,true) (0,true)+old N d R η P (0,false) (0,true))+
     128*E^2*(𝔼 G:Graph N d,Vu.DefectActualEnsembleFirstVariance.edgeScore G η P R)+25*(B+1)^2*bad))≤
        200*Vu.DefectActualTraceScaledPoint.energy N d R η+8*(8*|Cw₀ d|+128*|Co (B₀ d)|+25*(B₀ d+1)^2)*S
  linarith only [h₁,h₂,hOwn',hbad']
#print axioms actual
end Vu.DefectActualNativeBondWindow
