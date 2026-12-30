import scripts.DefectActualObservedStarMoment
/-! Mesoscopic second moment of the *original*, old-root neighbor
observable on the true random regular graph. There is no input
stochastic estimate and no assumed independent neighbors. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualFirstRootAverage Vu.DefectActualStarEnsemble
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualSourceRescaling Vu.DefectActualPairedEntryCap
  Vu.DefectActualBicyclicFlux Vu.DefectActualCommonStarScale Vu.DefectActualLocalStarScale
  Vu.DefectActualNativeFlipScore
namespace Vu.DefectActualNativeObservedMoment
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
        (𝔼 G:Graph N d,𝔼 t:Coordinates G j,if good R G then Vu.DefectActualStarMomentTransport.trunc
          (observe (state G t).val ((η:ℂ)*Complex.I) (E i) (E k)) else 0)≤
          2*(Vu.DefectActualScalarStarMean.budget N n j m h δ η L κ B 0+(512*cₙ*κ^2)*
           (64*(33:ℝ)^4*(B/((N:ℝ)*η))+
             1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))))+
          2*((1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2*(B/((N:ℝ)*η)))+
          (2*(2/(N:ℝ)^D)+2*bad N d j γ η+Vu.DefectActualBicyclicFluxLimit.flux N d j R (fun _=>True)):=by
  filter_upwards [Vu.DefectActualNativeStarMean.actual d D j n a b c β γ hd ha hb hc hc1 hβ hβc E i k hik,
    Vu.DefectActualAtHeightFailure.actual d D a b c β hd ha hb hc hc1 hβ hβc,
    eventually_ge_atTop 1] with N hstar hsrc hN
  intro hG η hη hband R l r C ε δ m h L cₙ κ B hr hR hr1 hδ hsmall hL sm hκ tiny hmax hB
  letI:=hG
  let Z:=(1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  have hm:=hstar hG η hη hband hr hR hr1 hδ hsmall hL sm hκ tiny hmax hB
  have hf:=hsrc hG η hη hband
  have hmass:Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>good R G ∧ ¬P G)≤2/(N:ℝ)^D:=hf
  have hZ:0≤Z:=sq_nonneg _
  have upper: (𝔼 G:Graph N d,if good R G ∧ P G then Z*((Vu.DefectActualEdgeResolventMoments.signal G η).im/((N:ℝ)*η)) else 0)≤Z*(B/((N:ℝ)*η)):=by
    have h:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>show (if good R G ∧ P G then Z*((Vu.DefectActualEdgeResolventMoments.signal G η).im/((N:ℝ)*η)) else 0)≤Z*(B/((N:ℝ)*η)) by
      by_cases h:good R G ∧ P G
      · rw [if_pos h]
        have hw:=Vu.DefectActualGlobalHYCap.signal_le G η B (by omega) (fun x=>literal_global G hd η hη a C l R hR h.1 h.2 x x)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (by positivity)) hZ
      · rw [if_neg h];positivity)
    rwa [Fintype.expect_const] at h
  have hobs:=Vu.DefectActualObservedStarMoment.actual E R γ η hη (by omega) (by omega) P i k hik
  dsimp only at hobs
  have base:(𝔼 G:Graph N d,if good R G ∧ P G then (𝔼 t:Coordinates G j,fullScore G E η r i k t) else 0)≤
      Vu.DefectActualScalarStarMean.budget N n j m h δ η L κ B 0+(512*cₙ*κ^2)*
        (64*(33:ℝ)^4*(B/((N:ℝ)*η))+1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))):=by
    convert hm using 1
    apply Finset.expect_congr rfl
    intro G _
    by_cases hg:good R G ∧ P G
    · exact (if_pos hg).trans (if_pos (show ok hd η a C l R G from hg)).symm
    · exact (if_neg hg).trans (if_neg (show ¬ok hd η a C l R G from hg)).symm
  exact hobs.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left base (by norm_num))
    (mul_le_mul_of_nonneg_left upper (by norm_num))) (add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left hmass (by norm_num)) _) _))
#print axioms actual
end Vu.DefectActualNativeObservedMoment
