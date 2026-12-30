import scripts.DefectActualNativeTraceWindow
/-! The same actual mesoscopic window simultaneously realizes every
physical old-block coordinate and its singly deleted bond Ward bound. -/
noncomputable section
open LocalLaw Filter
open scoped Classical Topology BigOperators
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualFirstRootAverage Vu.DefectActualUniformStarScales Vu.DefectActualNativeVarianceRate
 Vu.DefectActualLocalStarScale Vu.DefectActualBicyclicFlux Vu.DefectActualTraceWindowEnvelope
 Vu.DefectActualNativeTraceWindow Vu.DefectActualRegularSwitchLaw Vu.DefectActualUnclippedOldBlock
 Vu.DefectActualEnsembleFirstVariance Vu.DefectActualCappedEdgeMoment Vu.DefectActualPairedEntryCap
namespace Vu.DefectActualNativeMomentWindow
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def spec (N d:ℕ) (β η:ℝ) (hd:3≤d) (G:Graph N d):Prop:=
  RealSourceLocalLawAt (by omega) 12 (logarithmicRadius β d N) (sourceUniformLawConstant d) (param d η) (G:LocalLaw.RegularGraph N d)
def old (N d R:ℕ) (η:ℝ) (P:Graph N d→Prop) (i j:I 1):ℝ:=
  𝔼 G:Graph N d,if good R G ∧ P G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0
def Cw₀ (d:ℕ):ℝ:=Cw d (B₀ d) (Vu.DefectActualTraceWindowScores.F d)
set_option maxHeartbeats 1600000 in
theorem actual (d D:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    let x:=normalized N η;let v:=1/(N:ℝ);let P:=spec N d β η hd
    Nonempty (Graph N d)→v≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
    (∀i j:I 1,old N d R η P i j≤Cw₀ d*(x+exc N d D R γ η)) ∧
    (𝔼 G:Graph N d,edgeScore G η P R)≤Co (B₀ d)*(x+exc N d D R γ η):=by
  let hN':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  let hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  have hnat:=Vu.DefectActualNativeOldBlockVariance.actual d D 12 400 c β γ hd (by norm_num) (by norm_num) hc hc₁ hβ hβc
  have hown:=Vu.DefectActualNativeOwnCavity.actual d D 12 400 c β γ hd (by norm_num) (by norm_num) hc hc₁ hβ hβc
  have hs:∀ᶠ w:ℕ×ℝ in joint,Vu.DefectActualTraceWindowScores.scores d (t d w.1 β γ w.2):=(t_vanish d β γ hd hβ hγ).eventually (Vu.DefectActualTraceWindowScores.small d hd)
  filter_upwards [hN'.eventually hnat,hN'.eventually hown,hN'.eventually (eventually_ge_atTop 1),hN'.eventually (LocalLaw.eventually_log_ge_nat 1),hs,
    (hη'.mono_right nhdsWithin_le_nhds).eventually (Vu.DefectActualTraceWindowScores.height d hd),
    hη'.eventually (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y),(hη'.mono_right nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1),
    (hη'.eventually (Vu.DefectActualTraceSmallRadius.radius_pos d γ hd hγ)),hN'.eventually (Vu.DefectActualHYRadiusWindow.eventual_margin d β c hd hβ hβc)] with w hw ho hN hL hs hh hη h1 hr₁ hR
  intro N η R x v P hG hvη hX
  let l:=logarithmicRadius β d N;let r:=radius d γ η
  let ε:=error 12 (sourceUniformLawConstant d) d N l (param d η);let E:=err d r η ε
  let fac:=Vu.DefectActualSourceRescaling.factor d;let e:=ε/fac;let B:=(ε+finiteReferenceConstant d)/fac
  let L:=loss_j 1 (center d η) E;let κ:=kappa d L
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
  let F:=Vu.DefectActualNativeNBInverse.factor d
  let S:=x+exc N d D R γ η
  have hE₁:E≤1:=((le_max_left _ _).trans hm).trans (by norm_num)
  have hF₀:0≤F:=by dsimp only [F,Vu.DefectActualNativeNBInverse.factor];positivity
  have hW:=Vu.DefectActualNativeVarianceRate.budget N d D R γ η B (B₀ d) E F hd hη h1 hB hbb hE hE₁ hF₀ hx₁ hL₀ hL₁ hκ₀ hκ₁ hδ
  constructor
  · intro i j
    have hi:=hw hG η hη hz hr hR hr₁ hE hhm hL₀ hcL hκ₀ hcκ hm hB hδ hg2 hF i j
    exact hi.trans hW
  · have he:=ho hG η hη hz hr hR ((le_max_left _ _).trans hm) hB
    have hs:(𝔼 G:Graph N d,edgeScore G η P R)≤64*(33:ℝ)^4*(B/((N:ℝ)*η))+
          1024*(2*(2/(N:ℝ)^D)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)):=by
      apply Eq.trans_le _ he
      apply Finset.expect_congr rfl;intro G _;apply Finset.expect_congr rfl;intro e _
      by_cases h:good R G ∧ P G ∧ ownClose G e η (center d η) (Vu.DefectKestenMcKayCavityGlue.g d η)
      · exact (if_pos h).trans (if_pos h).symm
      · exact (if_neg h).trans (if_neg h).symm
    let Q:=2*(2/(N:ℝ)^D)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)
    have hQ:0≤Q:=by
      have hh:0≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
      have hO:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True)
      dsimp only [Q];positivity
    have hJ:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg N d 1 R (fun _=>True)
    have hS:S=x+(Q+Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True)):=rfl
    have hxS:x≤S:=by rw [hS];linarith
    have hQS:Q≤S:=by rw [hS];linarith
    have hbx:B/((N:ℝ)*η)≤B₀ d*S:=mul_le_mul hbb hxS hx (hB.trans hbb)
    apply hs.trans
    calc
      _≤64*33^4*(B₀ d*S)+1024*S:=add_le_add (mul_le_mul_of_nonneg_left hbx (by norm_num)) (mul_le_mul_of_nonneg_left hQS (by norm_num))
      _=_:=by unfold Co;ring
#print axioms actual
end Vu.DefectActualNativeMomentWindow
