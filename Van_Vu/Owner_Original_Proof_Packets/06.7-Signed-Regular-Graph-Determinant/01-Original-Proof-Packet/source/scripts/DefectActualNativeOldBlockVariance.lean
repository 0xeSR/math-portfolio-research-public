import scripts.DefectActualUnclippedOldBlock
import scripts.DefectActualNativeFirstVariance
/-! Unclipped first variance at every entry of the full old-edge block.
All random graph inputs originate in the pinned local law, simple
graph gap and original physical single-root / single-edge estimates. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualPhysicalForcingBudget Vu.DefectActualGraphFirstVariance Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualSourceDirectedCaps Vu.DefectActualCappedEdgeMoment Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualBicyclicFlux Vu.DefectActualLocalStarScale Vu.DefectActualEnsembleFirstVariance
  Vu.DefectActualSourceRescaling Vu.DefectActualFirstRootAverage Vu.DefectActualStarEnsemble
  Vu.DefectActualPairedEntryCap Vu.DefectActualNativeFirstVariance Vu.DefectActualUnclippedOldBlock
namespace Vu.DefectActualNativeOldBlockVariance
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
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
      ∀i j:I 1,(𝔼 G:Graph N d,(if good R G ∧ P G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0))≤
      8192*(1+B)^2*(2*F*(weight d*2*((d:ℝ)^2*root N d D R γ η B m h E L κ+
          (d:ℝ)^2*own N d D R γ η B)+(1+(d:ℝ))^2*δ^2*Vu.DefectActualCommonStarScale.bad N d 1 γ η)+δ^2*(2/(N:ℝ)^D)+own N d D R γ η B)+
      (B+1)^2*Vu.DefectActualCommonStarScale.bad N d 1 γ η:=by
  filter_upwards [Vu.DefectActualNativeFirstVariance.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,
    Vu.DefectActualNativeOwnCavity.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,eventually_ge_atTop 1] with N hvar hedge hN
  intro hG η hη hheight R l r C ε E δ m h L κ cₙ B F P hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs i j
  letI:=hG
  let V:=fun G:Graph N d=>if good R G ∧ P G then graphScore G η r else 0
  let S:=fun G:Graph N d=>edgeScore G η P R
  let U:=fun G:Graph N d=>point G γ η
  have hE1:E≤1/16:=(le_max_left _ _).trans hm
  have hS:(𝔼 G:Graph N d,S G)≤own N d D R γ η B:=by
    refine Eq.trans_le ?_ (hedge hG η hη hheight hr hR hE1 hB)
    apply Finset.expect_congr rfl;intro G _;apply Finset.expect_congr rfl;intro e _
    by_cases hh:good R G ∧ P G ∧ ownClose G e η (center d η) (g d η)
    · exact (if_pos hh).trans (if_pos hh).symm
    · exact (if_neg hh).trans (if_neg hh).symm
  have hV:=hvar hG η hη hheight hr hR hr1 hE hsmall hL hL1 hκ hκ1 hm hB hδ1 hlow habs
  have hU:(𝔼 G:Graph N d,U G)≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=base_bad (by omega) (by omega) γ η
  have hw(G:Graph N d):(if good R G ∧ P G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0)≤
      8192*(1+B)^2*(V G+S G)+(B+1)^2*U G:=by
    by_cases hp:good R G ∧ P G
    · simpa only [V,S,U,if_pos hp] using Vu.DefectActualUnclippedOldBlock.graph G η γ a C hd hη l R hr hR hp.1 hp.2 hE1 hB i j
    · simp only [V,if_neg hp,zero_add]
      have hse:0≤S G:=Finset.expect_nonneg (fun e _=>by split <;> positivity)
      have hue:0≤U G:=Finset.expect_nonneg (fun u _=>by unfold Vu.DefectActualNormalizedFirstVariance.bad;split <;> norm_num)
      positivity
  have ht:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>hw G)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect] at ht
  apply ht.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hV hS) (by positivity)) (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
#print axioms actual
end Vu.DefectActualNativeOldBlockVariance
