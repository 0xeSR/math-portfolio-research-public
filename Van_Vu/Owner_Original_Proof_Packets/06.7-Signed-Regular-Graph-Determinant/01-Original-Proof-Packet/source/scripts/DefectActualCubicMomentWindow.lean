import scripts.DefectActualAcceptedLogJet
import scripts.DefectActualNativeMomentLedger
import scripts.DefectActualAlternateScaledDrift
/-! At the original physical cutoff the actual third absolute switch
increment and the actual signed log Taylor residual obey the common
vanishing-integral envelope. This is the genuine finite probability
law without a postulated cubic moment bound. -/
noncomputable section
open LocalLaw Filter
open scoped Classical BigOperators Topology
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualNativeMomentWindow
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualSimpleSwitchRatio Vu.DefectActualDeletedPairComparison
 Vu.DefectActualAlternateRational Vu.DefectAlternateNumeratorJet Vu.DefectActualWeightedCross
 Vu.DefectActualAlternateLinearMean Vu.DefectActualAlternateFiniteDrift Vu.DefectActualUniformStarScales
 Vu.DefectActualTraceWindowEnvelope Vu.DefectUniformGraphEndpoint Vu.DefectActualNativeVarianceRate
 Vu.DefectActualNativeTraceWindow Vu.DefectActualAlternateWardEnergy
namespace Vu.DefectActualCubicMomentWindow
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def test (b:Bool) (η:ℝ) (q:Proposal N d→Prop) (s:Proposal N d):ℝ:=
  let D:=graphRatio (switchEquiv N d q) graphOf η s;let m:=center d η;let p:=Vu.DefectActualAlternateLinearMean.p₀ d η
  let a:=d1 m p (dev s η m p)
  if b then |Real.log ‖D‖|^3 else |Real.log ‖D‖-(D-1-a^2/2).re|
def avg (b:Bool) (N d R:ℕ) (β γ η:ℝ) (hd:3≤d):ℝ:=
  let q:=admiss R (radius d γ η) (spec N d β η hd)
  𝔼 s:Proposal N d,if guard q s then test b η q s else 0
set_option maxHeartbeats 1000000 in
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃K:ℝ,0≤K ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    Nonempty (Graph N d)→1/(N:ℝ)≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→∀b:Bool,
      avg b N d R β γ η hd≤K*(U d N β γ η*normalized N η+exc N d 4 R γ η):=by
  obtain ⟨K,hK,ht⟩:=Vu.DefectActualAcceptedLogJet.actual
  have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hf:=factor_pos d hd
  have hB:0≤B₀ d:=by unfold B₀;positivity
  refine ⟨K*(6*|Cw₀ d|+4*B₀ d),by positivity,?_⟩
  filter_upwards [Vu.DefectActualNativeMomentLedger.actual d 4 c β γ hd hc hc₁ hβ hβc hγ hγβ] with w hw
  intro N η R hG hv hX b
  let r:=radius d γ η;let P:=spec N d β η hd;let l:=logarithmicRadius β d N;let A:=sourceUniformLawConstant d
  let ε:=error 12 A d N l (param d η);let E:=err d r η ε;let q:=admiss R r P
  let T:=U d N β γ η*normalized N η+exc N d 4 R γ η
  obtain ⟨hN,hη,_,hr,hR,hE,hs,_,_,_,hres⟩:=hw hG hv hX
  have hh:avg b N d R β γ η hd≤(K*E)*stat N d R η P:=by
    rw [←real_joint,Finset.mul_expect]
    unfold avg;apply Finset.expect_le_expect;intro s _
    by_cases h:guard q s
    · have hΩ:Ω R P (graphOf s):=⟨h.2.1.1,h.2.1.2.1⟩
      simp only [if_pos hΩ]
      change (if guard q s then test b η q s else 0)≤_
      rw [if_pos h];have hval:=ht N d s η 12 A r l R hd hη hr hR hE hs h
      cases b
      · exact hval.2.1
      · exact hval.2.2
    · change (if guard q s then test b η q s else 0)≤_
      rw [if_neg h];split
      · apply mul_nonneg (mul_nonneg hK hE);exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
      · simp
  apply hh.trans;change (K*E)*stat N d R η P≤(K*_)*T
  rw [mul_assoc,mul_assoc];exact mul_le_mul_of_nonneg_left hres hK
#print axioms actual
end Vu.DefectActualCubicMomentWindow
