import scripts.DefectActualOwnCavityLaw
import scripts.DefectActualAtHeightFailure
/-! Actual same-edge cavity moment with every probabilistic error
discharged against the native simple graph law. Remaining conditions
are deterministic spectral/radius window inequalities, not graph events. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualBicyclicFlux Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectActualCappedEdgeMoment
  Vu.DefectActualCommonStarScale Vu.DefectActualLocalStarScale Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualNativeOwnCavity
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem actual (d D:ℕ) (a b c β γ:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,∀hG:Nonempty (Graph N d),∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      let R:=logarithmicRadius (c/4) d N
      let l:=logarithmicRadius β d N
      let C:=sourceUniformLawConstant d
      let ε:=error a C d N l (param d η)
      let B:=(ε+finiteReferenceConstant d)/factor d
      let cap:=fun (G:Graph N d) (e:OrientedEdge G)=>good R G ∧
        RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d) ∧
        ownClose G e η (center d η) (Vu.DefectKestenMcKayCavityGlue.g d η)
      radius d γ η≤l→4*l+1≤R→err d (radius d γ η) η ε≤1/16→0≤B→
      (𝔼 G:Graph N d,𝔼 e:OrientedEdge G,@ite ℝ (cap G e) (Classical.propDecidable _) (‖cavity G e η‖^2) 0)≤
        64*(33:ℝ)^4*(B/((N:ℝ)*η))+
          1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)):=by
  filter_upwards [Vu.DefectActualAtHeightFailure.actual d D a b c β hd ha hb hc hc1 hβ hβc,
    Filter.eventually_ge_atTop 1] with N h1 hN
  intro hG η hη hheight R l C ε B cap hr hR hsmall hB
  letI:=hG
  have hs:=h1 hG η hη hheight
  have hw:=Vu.DefectActualOwnCavityLaw.actual (N:=N) (d:=d) R l γ η a C hd (by omega) hη hr hR hsmall hB
  exact hw.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2)) _) _) (by norm_num : (0:ℝ)≤1024)) _)
#print axioms actual
end Vu.DefectActualNativeOwnCavity
