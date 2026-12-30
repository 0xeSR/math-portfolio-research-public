import scripts.DefectActualTraceScalarRate
import scripts.DefectActualTraceRemoveSpectralEvent
/-! Height-independent geometry cutoff and fixed-d rate for the true annealed trace on the native mesoscopic window. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualPhysicalForcingBudget Vu.DefectActualGraphFirstVariance Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualSourceDirectedCaps Vu.DefectActualCappedEdgeMoment Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualBicyclicFlux Vu.DefectActualLocalStarScale Vu.DefectActualEnsembleFirstVariance
  Vu.DefectActualSourceRescaling Vu.DefectActualFirstRootAverage Vu.DefectActualStarEnsemble
  Vu.DefectActualPairedEntryCap Vu.DefectActualNativeFirstVariance Vu.DefectActualUnclippedOldBlock
open Vu.DefectActualSharpTraceLedger Vu.DefectActualTraceRootCoercivity
open Vu.DefectActualNativeSharpTrace Vu.DefectActualNativeVarianceRate Vu.DefectActualUniformStarScales
namespace Vu.DefectActualNativeTraceRate
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
set_option maxHeartbeats 1200000 in
theorem actual (d D:ℕ) (a b c β γ B₀ K:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,0<η→η≤1→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      let R:=logarithmicRadius (c/4) d N
      let l:=logarithmicRadius β d N
      let r:=radius d γ η
      let C:=sourceUniformLawConstant d
      let ε:=error a C d N l (param d η)
      let E:=err d r η ε
      let δ:=16*E
      let m:=center d η
      let h:=g d η
      let L:=loss_j 1 m E
      let κ:=kappa d L
      let cₙ:ℝ:=Fintype.card (I d)
      let B:=(ε+finiteReferenceConstant d)/factor d
      let F:=Vu.DefectActualNativeNBInverse.factor d
      let k:=Vu.DefectUniformGraphTransportLedger.kappa d η
      let e:=ε/factor d;let n:=polynomialError N e
      let x:=normalized N η;let v:=1/(N:ℝ)
      let bad:=exc N d D R γ η;let W₀:=|Cw d B₀ F|
      B≤B₀→x≤1→L≤1→κ≤1→e≤1→0<K→K≤k→
      r≤l→4*l+1≤R→1≤r→0≤E→((1:ℕ):ℝ)*(‖m⁻¹‖*E)≤1/2→0≤L→8*cₙ*L≤1→0≤κ→cₙ*κ≤1/8→max E L≤1/16→0≤B→
      δ≤1→2*δ≤‖h‖→F*(2*δ^2)*(d:ℝ)^2≤1/2→
      0≤e→6*(2*n)≤1/2→‖curv d η‖*e≤k/2→
      (𝔼 G:Graph N d,(if good R G then ‖Vu.DefectActualEdgeResolventMoments.signal G η-m‖^2 else 0))≤
        Vu.DefectActualTraceScalarRate.C B₀ W₀ K*(E*x+(e+v)*(x+bad)+v^2)+(1/η+1)^2*(2/(N:ℝ)^D):=by
  filter_upwards [Vu.DefectActualNativeSharpTrace.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,
    Vu.DefectActualTraceRemoveSpectralEvent.actual d D a b c β hd ha hb hc hc1 hβ hβc] with N htr hrem
  intro hG η hη h1 hz R l r C ε E δ m h L κ cₙ B F k e n x v bad W₀ hbb hx₁ hL₁ hκ₁ he₁ hK hKk
    hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs he hn hcurv
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let W:=oldBudget N d D R γ η B m h E L κ δ F
  let β₀:=2*(2/(N:ℝ)^D)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)
  have hηd:η≤d:=h1.trans (by exact_mod_cast (show 1≤d by omega))
  have htr':=htr hG η hη hηd hz hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs he hn hcurv
  have hrem':=hrem hG η hη hz
  have hE₁:E≤1:=le_trans ((le_max_left _ _).trans hm) (by norm_num)
  have hF:0≤F:=by dsimp only [F,Vu.DefectActualNativeNBInverse.factor];positivity
  have hx:0≤x:=by dsimp only [x,normalized];positivity
  have hv:0≤v:=by dsimp only [v];positivity
  have hJ₀:0≤Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True):=Vu.DefectActualBicyclicFluxLimit.flux_nonneg _ _ _ _ _
  have hO:0≤Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg _ _ _ _
  have hb₀:0≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
  have hb:0≤bad:=by dsimp only [bad,exc];positivity
  have hJ:β₀≤bad:=by dsimp only [β₀,bad,exc];linarith only [hJ₀]
  have hW:W≤W₀*(x+bad):=(budget N d D R γ η B B₀ E F hd hη h1 hB hbb hE hE₁ hF hx₁ hL hL₁ hκ hκ₁ hδ1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hx hb))
  have hs:=Vu.DefectActualTraceScalarRate.scalar x v e E k K B B₀ W W₀ β₀ bad hx hv he he₁ hE hb hB hbb hW (abs_nonneg _) hJ hK hKk
  have hh:(𝔼 G:Graph N d,(if good R G ∧ P G then ‖Vu.DefectActualEdgeResolventMoments.signal G η-m‖^2 else 0))≤Vu.DefectActualTraceScalarRate.rhs x v e E k B W β₀:=by
    apply htr'.trans_eq;dsimp only [Vu.DefectActualTraceScalarRate.rhs,polynomialError,x,normalized,v];ring
  exact hrem'.trans (add_le_add_right (hh.trans hs) _)
#print axioms actual
end Vu.DefectActualNativeTraceRate
