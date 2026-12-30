import scripts.DefectActualAlternateGlobalJet
import scripts.DefectActualAtHeightFailure
import scripts.DefectActualNativeBondWindow
/-! Both finite alternate-drift costs are bounded over the actual native
random graph law by C[U/(N eta)+exc], with no unproved stochastic input. -/
noncomputable section
open Matrix LocalLaw Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualSourceRescaling Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualBicyclicFlux Vu.DefectActualLocalStarScale
 Vu.DefectActualNativeVarianceRate Vu.DefectActualUniformStarScales Vu.DefectActualTraceWindowEnvelope
 Vu.DefectActualNativeTraceWindow Vu.DefectActualNativeMomentWindow Vu.DefectActualAlternateWardEnergy
 Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualDeletedPairComparison Vu.DefectActualAlternateFiniteDrift Vu.DefectActualWeightedCross
namespace Vu.DefectActualAlternateNativeError
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
def alt (N d R r:ℕ) (η:ℝ) (P:Graph N d→Prop) (F:Graph N d→ℂ):ℂ:=
    masked (guard (admiss R r P)) (fun t=>F (graphOf t)*Y η t)
def proxy (N d R:ℕ) (η:ℝ) (P:Graph N d→Prop) (F:Graph N d→ℂ):ℂ:=
    masked (fun t=>Ω R P (graphOf t)) (fun t=>F (graphOf t)*V η t)
set_option maxHeartbeats 1200000 in
theorem actual (d D:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃C:ℝ,0≤C ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    let r:=radius d γ η;let P:=spec N d β η hd
    Nonempty (Graph N d) → 1/(N:ℝ)≤η → Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im →
    ∀F:Graph N d→ℂ,(∀G,‖F G‖≤1) →
    ‖alt N d R r η P F-proxy N d R η P F‖≤C*(U d N β γ η*normalized N η+exc N d D R γ η):=by
  have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hf:=factor_pos d hd
  have hB:0≤B₀ d:=by unfold B₀;positivity
  obtain ⟨K,hK,hfinite⟩:=Vu.DefectActualAlternateFiniteDrift.finite
  obtain ⟨M,hM,hM₀⟩:=Vu.DefectActualAlternateGlobalJet.actual d (B₀ d) hB
  refine ⟨K*(6*|Cw₀ d|+4*B₀ d)+M,by positivity,?_⟩
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  have hsm:∀ᶠ w:ℕ×ℝ in joint,t d w.1 β γ w.2≤1/336:=(t_vanish d β γ hd hβ hγ).eventually_le_const (by norm_num)
  have hfail:=Vu.DefectActualAtHeightFailure.actual d D 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hβ hβc
  filter_upwards [Vu.DefectActualNativeMomentWindow.actual d D c β γ hd hc hc₁ hβ hβc hγ hγβ,hsm,
     hn'.eventually hfail,hn'.eventually (eventually_ge_atTop 1),hn'.eventually (LocalLaw.eventually_log_ge_nat 1),
     hn'.eventually (Vu.DefectActualHYRadiusWindow.eventual_margin d β c hd hβ hβc),hη'.eventually (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y),
     (hη'.mono_right nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1)] with w hmoment hs hbad hN hL hR hη h1
  intro N η R r P hG hv hX F hF
  letI:=hG
  let l:=logarithmicRadius β d N;let A:=sourceUniformLawConstant d;let ε:=error 12 A d N l (param d η);let E:=err d r η ε
  let x:=normalized N η;let Z:=exc N d D R γ η;let T:=U d N β γ η*x+Z
  have hr:=Vu.DefectActualHYRadiusWindow.radii d N γ β η hd (by omega) hγ.le hγβ hv h1
  obtain ⟨he,hE,heB,hEU,hBU⟩:=envelopes d N β γ η hd hN hη h1 hγ.le hL hX
  have hn₀:0<(N:ℝ):=by exact_mod_cast hN
  have hx:0≤x:=by unfold x normalized;positivity
  have hut:U d N β γ η≤t d N β γ η:=le_add_of_nonneg_right (by positivity)
  have hsmall:168*E≤1/2:=by linarith only [hEU,hut,hs]
  have hbb:(ε+finiteReferenceConstant d)/factor d≤B₀ d:=by unfold B₀;rw [add_div];apply add_le_add_right;linarith only [heB,hBU,hut,hs]
  have hβmass:=hbad hG η hη (show Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)≤(param d η).im from by
    rw [show Real.log (N:ℝ)^(400:ℝ)=Real.log (N:ℝ)^400 from Real.rpow_natCast _ 400]
    exact (div_le_iff₀ hn₀).mpr (by simpa only [mul_comm] using hX))
  have hcost:β₀ R γ η P≤Z:=by
    have hfz:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg N d 1 R (fun _=>True)
    unfold β₀ Z exc
    apply le_trans _ (le_add_of_nonneg_right hfz)
    exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left hβmass (by norm_num)) _) _
  have hZ:0≤Z:=by
    have h₁:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True)
    have h₂:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg N d 1 R (fun _=>True)
    have hb:0≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
    unfold Z exc;positivity
  have hZT:Z≤T:=le_add_of_nonneg_left (mul_nonneg (hE.trans hEU) hx)
  have hET:E*x≤T:=(mul_le_mul_of_nonneg_right hEU hx).trans (le_add_of_nonneg_right hZ)
  have hgain:E*(x+Z)≤T:=by
    rw [mul_add];exact add_le_add (mul_le_mul_of_nonneg_right hEU hx)
      ((mul_le_mul_of_nonneg_right (show E≤1 by linarith only [hsmall]) hZ).trans_eq (one_mul _))
  have hm:∀i j:Vu.DefectActualPairedEntryCap.I 1,E*old N d R η P i j≤|Cw₀ d| *T:=by
    intro i j;apply (mul_le_mul_of_nonneg_left ((hmoment hG hv hX).1 i j) hE).trans
    rw [mul_left_comm];exact mul_le_mul (le_abs_self _) hgain (mul_nonneg hE (add_nonneg hx hZ)) (abs_nonneg _)
  have hav:=Vu.DefectActualAlternateWardEnergy.average N d R η (B₀ d) (by omega) (by omega) hη P hB (fun G hg=>
    Vu.DefectActualAlternateWardEnergy.signal_bound G η (B₀ d) (by omega) (by omega) (fun v=>(literal_global G hd η hη 12 A l R hR hg.1 hg.2 v v).trans hbb))
  have htot:E*stat N d R η P≤(6*|Cw₀ d|+4*B₀ d)*T:=by
    apply (mul_le_mul_of_nonneg_left hav hE).trans
    change E*(2*(old N d R η P (0,false) (0,false)+old N d R η P (0,true) (0,true)+old N d R η P (0,false) (0,true))+4*B₀ d*x)≤_
    linarith only [hm (0,false) (0,false),hm (0,true) (0,true),hm (0,false) (0,true),mul_le_mul_of_nonneg_left hET hB]
  have hw:=hfinite N d η 12 A γ M l R (by omega) hd hη hr hR hE hsmall hM (hM₀ N l R η 12 A hd hη hR hbb) F hF
  apply hw.trans
  change K*E*stat N d R η P+M*β₀ R γ η P≤(K*(6*|Cw₀ d|+4*B₀ d)+M)*T
  linarith only [mul_le_mul_of_nonneg_left htot hK,mul_le_mul_of_nonneg_left (hcost.trans hZT) hM]
#print axioms actual
end Vu.DefectActualAlternateNativeError
