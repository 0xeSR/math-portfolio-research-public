import scripts.DefectActualStarEnsemble
/-! Native uniform labelled graph AND full marked-law two-edge comparison.
All probabilistic hypotheses for the own-mate, trace, puncture and
switch are discharged. The remaining finite conditions are numerical
height/radius/smallness inequalities only. The output is a research
ingredient, not a determinant CLT. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualFirstRootAverage Vu.DefectActualStarEnsemble
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualSourceRescaling Vu.DefectActualPairedEntryCap
  Vu.DefectActualScalarStarMean Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualBicyclicFlux Vu.DefectActualCommonStarScale Vu.DefectActualLocalStarScale
namespace Vu.DefectActualNativeStarMean
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
set_option maxHeartbeats 1000000 in
theorem actual (d D j n:ℕ) (a b c β γ:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32) (E:Fin n≃Fin j×Fin d) (i k:Fin n) (hik:i≠k):
    ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      let R:=logarithmicRadius (c/4) d N
      let l:=logarithmicRadius β d N
      let r:=radius d γ η
      let C:=sourceUniformLawConstant d
      let ε:=error a C d N l (param d η)
      let δ:=err d r η ε
      let m:=center d η
      let h:=g d η
      let L:=loss_j j m δ
      let cₙ:ℝ:=Fintype.card (I n)
      let κ:=kappa n L
      let B:=(ε+finiteReferenceConstant d)/factor d
      r≤l→4*l+1≤R→1≤r→0≤δ→(j:ℝ)*(‖m⁻¹‖*δ)≤1/2→0≤L→8*cₙ*L≤1→0≤κ→cₙ*κ≤1/8→max δ L≤1/16→0≤B→
        (𝔼 G:Graph N d,if ok hd η a C l R G then (𝔼 t:Coordinates G j,fullScore G E η r i k t) else 0)≤
          budget N n j m h δ η L κ B 0+(512*cₙ*κ^2)*
           (64*(33:ℝ)^4*(B/((N:ℝ)*η))+
             1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))):=by
  filter_upwards [Vu.DefectActualNativeOwnCavity.actual d D a b c β γ hd ha hb hc hc1 hβ hβc,eventually_ge_atTop 1] with N hedge hN
  intro hG η hη hband R l r C ε δ m h L cₙ κ B hr hR hr1 hδ hsmall hL sm hκ tiny hmax hB
  letI:=hG
  have hδ16:δ≤1/16:=(le_max_left _ _).trans hmax
  have hw:=Vu.DefectActualStarEnsemble.actual (N:=N) E hd η hη a C r l R (by omega) hr hR hr1 hδ (hδ16.trans (by norm_num)) hsmall hL sm hκ tiny hmax hB i k hik
  have norm:=hedge hG η hη hband hr hR hδ16 hB
  let cap:=fun (G:Graph N d) (e:OrientedEdge G)=>good R G ∧
    RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d) ∧ ownClose G e η m h
  have same(G:Graph N d)(u:OrientedEdge G):(@ite ℝ (ok hd η a C l R G ∧ ownClose G u η m h)
      (Classical.propDecidable _) (‖cavity G u η‖^2) 0)=@ite ℝ (cap G u) (Classical.propDecidable _) (‖cavity G u η‖^2) 0:=by
    by_cases h₀:cap G u
    · exact (if_pos (show ok hd η a C l R G ∧ ownClose G u η m h from ⟨⟨h₀.1,h₀.2.1⟩,h₀.2.2⟩)).trans (if_pos h₀).symm
    · exact (if_neg (show ¬(ok hd η a C l R G ∧ ownClose G u η m h) from fun a=>h₀ ⟨a.1.1,a.1.2,a.2⟩)).trans (if_neg h₀).symm
  have hcore:(𝔼 G:Graph N d,𝔼 u:OrientedEdge G,@ite ℝ (ok hd η a C l R G ∧ ownClose G u η m h) (Classical.propDecidable _) (‖cavity G u η‖^2) 0)≤
      64*(33:ℝ)^4*(B/((N:ℝ)*η))+1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)):=by
    simp only [same];exact norm
  exact hw.trans (add_le_add_left (mul_le_mul_of_nonneg_left hcore (by positivity)) _)
#print axioms actual
end Vu.DefectActualNativeStarMean
