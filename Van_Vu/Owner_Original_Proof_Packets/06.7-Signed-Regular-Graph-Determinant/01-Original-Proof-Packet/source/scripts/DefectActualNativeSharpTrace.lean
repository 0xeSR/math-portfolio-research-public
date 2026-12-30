import scripts.DefectActualSharpTraceLedger
import scripts.DefectActualTraceSquareTransfer
import scripts.DefectActualTraceNativeBudgets
/-! Sharp positive-axis annealed mean-square trace from the genuine simple graph source, single-star energy and reversible anti-inversion. No two-root trace hypothesis, graphwise variance assumption, or a priori optimal local law. The integrated limits and other weighted ODE terms are independent. -/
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
namespace Vu.DefectActualNativeSharpTrace
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def oldBudget (N d D R:ℕ) (γ η B:ℝ) (m h:ℂ) (E L κ δ F:ℝ):ℝ:=
      8192*(1+B)^2*(2*F*(weight d*2*((d:ℝ)^2*root N d D R γ η B m h E L κ+
          (d:ℝ)^2*own N d D R γ η B)+(1+(d:ℝ))^2*δ^2*Vu.DefectActualCommonStarScale.bad N d 1 γ η)+δ^2*(2/(N:ℝ)^D)+own N d D R γ η B)+
      (B+1)^2*Vu.DefectActualCommonStarScale.bad N d 1 γ η
set_option maxHeartbeats 1400000 in
theorem actual (d D:ℕ) (a b c β γ:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,0<η→η≤d→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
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
      let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
      let k:=Vu.DefectUniformGraphTransportLedger.kappa d η
      let e:=ε/factor d;let n:=polynomialError N e
      let W:=oldBudget N d D R γ η B m h E L κ δ F
      let β₀:=2*(2/(N:ℝ)^D)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)
      r≤l→4*l+1≤R→1≤r→0≤E→((1:ℕ):ℝ)*(‖m⁻¹‖*E)≤1/2→0≤L→8*cₙ*L≤1→0≤κ→cₙ*κ≤1/8→max E L≤1/16→0≤B→
      δ≤1→2*δ≤‖h‖→F*(2*δ^2)*(d:ℝ)^2≤1/2→
      0≤e→6*(2*n)≤1/2→‖curv d η‖*e≤k/2→
      (𝔼 G:Graph N d,(if good R G ∧ P G then ‖Vu.DefectActualEdgeResolventMoments.signal G η-m‖^2 else 0))≤
      8/k^2*(8*(4*(28+16*(1+e))*336*E/((N:ℝ)*η)+
       (2*n)*(constant B*(32*(3*W+3*(B/((N:ℝ)*η))))+β₀))+(4*(3+4*(1+e))/(N:ℝ))^2):=by
  filter_upwards [Vu.DefectActualNativeOldBlockVariance.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,
    Vu.DefectActualAtHeightFailure.actual d D a b c β hd ha hb hc hc1 hβ hβc,eventually_ge_atTop 1] with N hOld hFail hN
  intro hG η hη hηd hheight R l r C ε E δ m h L κ cₙ B F P k e n W β₀ hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs he hn hcurv
  letI:=hG
  let Ω:=fun G:Graph N d=>good R G ∧ P G
  let q:=Vu.DefectActualOrdinaryRejection.admiss R r P
  let V:=fun G:Graph N d=>Vu.DefectActualRestrictedTraceTest.V G η
  let Rej:=Vu.DefectActualRestrictedTraceTest.reject q
  have hN':0<N:=by omega
  have hW(i j:I 1):(𝔼 G:Graph N d,(if Ω G then (𝔼 ed:OrientedEdge G,cost G η i j ed) else 0))≤W:=
    hOld hG η hη hheight hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs i j
  have hV:(𝔼 G:Graph N d,select Ω V G)≤32*(3*W+3*(B/((N:ℝ)*η))):=by
    refine Eq.trans_le ?_ (Vu.DefectActualTraceNativeBudgets.variance R l a C η hd hN' hη hR W hB hW)
    apply Finset.expect_congr rfl;intro G _
    by_cases h₀:Ω G
    · exact (if_pos h₀).trans (if_pos h₀).symm
    · exact (if_neg h₀).trans (if_neg h₀).symm
  have hrej:=Vu.DefectActualTraceNativeBudgets.rejection R γ η hN' (by omega : 0<d) P
  have hf:=hFail hG η hη hheight
  have hj:(𝔼 G:Graph N d,select Ω Rej G)≤β₀:=by
    refine Eq.trans_le ?_ (hrej.trans (add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2)) _) _))
    apply Finset.expect_congr rfl;intro G _
    by_cases h₀:Ω G
    · exact (if_pos h₀).trans (if_pos h₀).symm
    · exact (if_neg h₀).trans (if_neg h₀).symm
  have hE1:E≤1:=le_trans ((le_max_left _ _).trans hm) (by norm_num)
  have hpol:=Vu.DefectActualSharpTraceLedger.actual (N:=N) (d:=d) R r l a C η hN' hd hη hηd hr hR he hE hE1 hB hn
  let H:=4*(28+16*(1+e))*336*E/((N:ℝ)*η)
  have hn₀:0≤2*n:=by dsimp only [n,polynomialError];positivity
  have hB₀:0≤constant B:=by unfold constant;positivity
  have hh:(𝔼 G:Graph N d,select Ω (fun G=>‖Vu.DefectActualMesoscopicCompression.D N d η (Vu.DefectActualEdgeResolventMoments.signal G η)-1‖^2) G)≤
      8*(H+(2*n)*(constant B*(32*(3*W+3*(B/((N:ℝ)*η))))+β₀)):=hpol.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hV hB₀) hj) hn₀) _) (by norm_num))
  have hx:=Vu.DefectActualTraceSquareTransfer.actual (N:=N) (d:=d) η a C hN' hd hη hηd l Ω (fun _ h=>h.2) he hcurv
  refine Eq.trans_le ?_ (hx.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (div_nonneg (by norm_num) (sq_nonneg _))))
  apply Finset.expect_congr rfl;intro G _
  by_cases h₀:Ω G
  · exact (if_pos h₀).trans (if_pos h₀).symm
  · exact (if_neg h₀).trans (if_neg h₀).symm
#print axioms actual
end Vu.DefectActualNativeSharpTrace
