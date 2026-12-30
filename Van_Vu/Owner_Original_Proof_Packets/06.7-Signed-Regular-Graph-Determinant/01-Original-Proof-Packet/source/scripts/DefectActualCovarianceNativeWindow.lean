import scripts.DefectActualPhysicalCovarianceReduction
import scripts.DefectActualCubicTransportEnvelope
import scripts.DefectActualQuadraticTraceIntegral
/-! The physical covariance of arbitrary designated off-diagonal supports
has its claimed sole singular term on the actual uniform random graph.
The full error is explicitly integrable over the shrinking height window. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualCrossProductBudget Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualChosenCovariance Vu.DefectActualAlternateScaledDrift
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectUniformGraphEndpoint
 Vu.DefectActualDeletedPairComparison Vu.DefectActualPhysicalCovarianceReduction Vu.DefectActualNativeTraceWindow
 Vu.DefectActualNativeMomentWindow Vu.DefectActualTraceWindowEnvelope Vu.DefectActualNativeVarianceRate
 Vu.DefectActualUniformStarScales
namespace Vu.DefectActualCovarianceNativeWindow
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def diff (N d R:ℕ) (γ β η c:ℝ) (hd:3≤d) (sb:Bool) (i j k t:Fin 4):ℂ:=
 let P:=spec N d β η hd;let F:=fun G:Graph N d=>phase c (centeredX η G);let q:=admiss R (radius d γ η) P
 (N:ℂ)*masked (guard q) (fun s=>F (graphOf s)*physical η sb i j k t s)-
      (𝔼 G:Graph N d,if Ω R P G then F G*signalTerm sb i j k t G η else 0)
theorem scalar (E B K c b x T:ℝ) (hE:0≤E) (hs:E≤1) (hB:0≤B) (hK:0≤K) (hc:|c|≤1)
  (hx:0≤x) (hb:0≤b) (hbT:b≤T) (hET:E*x≤T):
  (2*(258*E)^2+(4*B)^2)*b+(K*E+|c| *(168*E)*(K*E+4))*(8*(B*x))≤
    (2*258^2+(4*B)^2+8*B*(K+168*(K+4)))*T:=by
  have hcap:258*E≤258:=by linarith only [hs]
  have hsq:=pow_le_pow_left₀ (by positivity : 0≤258*E) hcap 2
  have h₁:(2*(258*E)^2+(4*B)^2)*b≤(2*258^2+(4*B)^2)*T:=mul_le_mul (by linarith only [hsq]) hbT hb (by positivity)
  have hke:K*E+4≤K+4:=by linarith only [mul_le_mul_of_nonneg_left hs hK]
  have hkc:(|c| *168)*(K*E+4)≤168*(K+4):=mul_le_mul (by linarith only [hc]) hke (by positivity) (by norm_num)
  have h₂:8*B*(K+(|c| *168)*(K*E+4))*(E*x)≤8*B*(K+168*(K+4))*T:=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left hkc K) (by positivity)) hET (mul_nonneg hE hx) (by positivity)
  linarith only [h₁,h₂]
def ledger (N d R:ℕ) (β γ C η:ℝ):ℝ:=C*q d N β γ η+48*(1+B₀ d+Vu.DefectActualQuadraticTraceIntegral.stat N d R η)
set_option maxHeartbeats 1200000 in
theorem point (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃C:ℝ,0≤C ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    Nonempty (Graph N d)→1/(N:ℝ)≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
    ∀(u:ℝ)(sb:Bool)(i j k t:Fin 4),|u|≤1→i≠j→k≠t→‖diff N d R γ β η u hd sb i j k t‖≤ledger N d R β γ C η:=by
  let B:=B₀ d
  have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
  have hf:=factor_pos d hd
  have hB:0≤B:=by unfold B B₀;positivity
  have hK:0≤K:=by unfold K;positivity
  let C:=2*258^2+(4*B)^2+8*B*(K+168*(K+4));have hC:0≤C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  filter_upwards [Vu.DefectActualNativeMomentLedger.actual d 4 c β γ hd hc hc₁ hβ hβc hγ hγβ,
     hn'.eventually (Vu.DefectActualCubicTransportEnvelope.scale d c β γ hd hc.le hc₁ hγ.le)] with w hw hz
  intro N η R hG hv hX u sb i j k t hu hij hkt
  let r:=radius d γ η;let P:=spec N d β η hd;let l:=logarithmicRadius β d N;let A:=sourceUniformLawConstant d
  let ε:=error 12 A d N l (param d η);let E:=err d r η ε;let x:=normalized N η;let T:=U d N β γ η*x+exc N d 4 R γ η
  obtain ⟨hN,hη,h1,hr,hR,hE,hs,hbj,hET,hB₀,_⟩:=hw hG hv hX
  have hb:0 ≤ β₀ R γ η P:=by
    have hbad:0≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
    have hmass:0 ≤ Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>Vu.DefectActualBicyclicFlux.good R G ∧ ¬P G):=Finset.expect_nonneg (fun _ _=>by split <;> norm_num)
    have hflux:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True);unfold β₀;positivity
  have ht:=Vu.DefectActualPhysicalCovarianceReduction.actual η 12 A γ u B R l hN hd hη h1 hB hG sb i j k t hij hkt hr hR hE (by linarith only [hs]) hB₀
  have hp:=scalar E B K u (β₀ R γ η P) x T hE (by linarith only [hs]) hB hK hu (by unfold x normalized;positivity) hb hbj hET
  change ‖diff N d R γ β η u hd sb i j k t‖≤_ at ht
  apply ht.trans;unfold ledger;apply add_le_add_right
  have hfac:B/((N:ℝ)*η)=B*x:=by rfl
  rw [hfac]
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)).trans
  rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (hz hG η hv h1) hC
#print axioms scalar
#print axioms point
end Vu.DefectActualCovarianceNativeWindow
