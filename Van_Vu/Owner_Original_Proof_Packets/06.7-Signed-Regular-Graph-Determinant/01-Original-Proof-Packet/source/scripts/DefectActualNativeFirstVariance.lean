import scripts.DefectActualEnsembleFirstVariance
/-! Direct source-native, one-graph diagonal cavity second moment.
No assumed stochastic estimate remains: the three probability inputs
are the proved original root minor, the original missing edge, and the
actual uniform-graph bottom-gap estimate. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualPhysicalForcingBudget Vu.DefectActualGraphFirstVariance Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualSourceDirectedCaps Vu.DefectActualCappedEdgeMoment Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualBicyclicFlux Vu.DefectActualLocalStarScale Vu.DefectActualEnsembleFirstVariance
  Vu.DefectActualSourceRescaling Vu.DefectActualFirstRootAverage Vu.DefectActualStarEnsemble
  Vu.DefectActualPairedEntryCap
namespace Vu.DefectActualNativeFirstVariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def own (N d D R:ℕ) (γ η B:ℝ):ℝ:=64*(33:ℝ)^4*(B/((N:ℝ)*η))+
  1024*(2*(2/(N:ℝ)^D)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))
def root (N d D R:ℕ) (γ η B:ℝ) (m h:ℂ) (δ L κ:ℝ):ℝ:=
 (d:ℝ)^2*(2*(Vu.DefectActualScalarStarMean.budget N d 1 m h δ η L κ B 0+(512*(Fintype.card (I d):ℝ)*κ^2)*own N d D R γ η B)+
  2*((1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2*(B/((N:ℝ)*η)))+
  (2*(2/(N:ℝ)^D)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True)))
set_option maxHeartbeats 1400000 in
theorem actual (d D:ℕ) (a b c β γ:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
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
      r≤l→4*l+1≤R→1≤r→0≤E→((1:ℕ):ℝ)*(‖m⁻¹‖*E)≤1/2→0≤L→8*cₙ*L≤1→0≤κ→cₙ*κ≤1/8→max E L≤1/16→0≤B→
      δ≤1→2*δ≤‖h‖→F*(2*δ^2)*(d:ℝ)^2≤1/2→
      (𝔼 G:Graph N d,if good R G ∧ P G then graphScore G η r else 0)≤
      2*F*(weight d*2*((d:ℝ)^2*root N d D R γ η B m h E L κ+
          (d:ℝ)^2*own N d D R γ η B)+(1+(d:ℝ))^2*δ^2*Vu.DefectActualCommonStarScale.bad N d 1 γ η)+δ^2*(2/(N:ℝ)^D):=by
  filter_upwards [Vu.DefectActualNativeRootEnergy.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,
    Vu.DefectActualNativeOwnCavity.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,
    Vu.DefectActualComplexNBInverse.overwhelming d D c hd hc hc1,eventually_ge_atTop 1] with N hroot hedge hgap hN
  intro hG η hη hheight R l r C ε E δ m h L κ cₙ B F P hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs
  letI:=hG
  have hE1:E≤1/16:=(le_max_left _ _).trans hm
  have hδ:0≤δ:=mul_nonneg (by norm_num) hE
  have hSr:(𝔼 G:Graph N d,if good R G then rootScore G η else 0)≤root N d D R γ η B m h E L κ:=
    hroot hG η hη hheight hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB
  have hSe:(𝔼 G:Graph N d,edgeScore G η P R)≤own N d D R γ η B:=by
    have he:=hedge hG η hη hheight hr hR hE1 hB
    refine Eq.trans_le ?_ he
    apply Finset.expect_congr rfl;intro G _
    apply Finset.expect_congr rfl;intro e _
    by_cases h:good R G ∧ P G ∧ ownClose G e η (center d η) (g d η)
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  have hF:0≤F:=by unfold F Vu.DefectActualNativeNBInverse.factor;positivity
  have hW:0≤weight d:=by unfold weight;positivity
  have hSf:Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>good R G ∧ ¬Vu.DefectActualComplexNBInverse.good G)≤2/(N:ℝ)^D:=by
    rw [Vu.DefectActualAtHeightFailure.exact_mass];exact hgap hG
  have htotal:=Vu.DefectActualEnsembleFirstVariance.actual (by omega : 0<N) hd η γ a C hη l R hr hR hE1 hδ hδ1 hlow habs
  apply htotal.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hSr (sq_nonneg _)) (mul_le_mul_of_nonneg_left hSe (sq_nonneg _))) (mul_nonneg hW (by norm_num))) _) (mul_nonneg (by norm_num) hF))
    (mul_le_mul_of_nonneg_left hSf (sq_nonneg _))
#print axioms actual
end Vu.DefectActualNativeFirstVariance
