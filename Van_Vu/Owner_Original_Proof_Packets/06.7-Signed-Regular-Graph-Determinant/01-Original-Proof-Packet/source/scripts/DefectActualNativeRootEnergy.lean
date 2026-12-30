import scripts.DefectActualSingleRootEnergy
import scripts.DefectActualNativeObservedMoment
/-! Actual original uniform graph with only one uniformly chosen vertex;
all auxiliary roots, root orders and edge marks have been integrated out. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualFirstRootAverage Vu.DefectActualStarEnsemble
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualSourceRescaling Vu.DefectActualPairedEntryCap
  Vu.DefectActualBicyclicFlux Vu.DefectActualCommonStarScale Vu.DefectActualLocalStarScale
  Vu.DefectActualNativeFlipScore
open Vu.DefectActualSingleRootEnergy
namespace Vu.DefectActualNativeRootEnergy
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
set_option maxHeartbeats 1200000 in
theorem actual (d D:ℕ) (a b c β γ:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      let R:=logarithmicRadius (c/4) d N
      let l:=logarithmicRadius β d N
      let r:=radius d γ η
      let C:=sourceUniformLawConstant d
      let ε:=error a C d N l (param d η)
      let δ:=err d r η ε
      let m:=center d η
      let h:=g d η
      let L:=loss_j 1 m δ
      let cₙ:ℝ:=Fintype.card (I d)
      let κ:=kappa d L
      let B:=(ε+finiteReferenceConstant d)/factor d
      r≤l→4*l+1≤R→1≤r→0≤δ→((1:ℕ):ℝ)*(‖m⁻¹‖*δ)≤1/2→0≤L→8*cₙ*L≤1→0≤κ→cₙ*κ≤1/8→max δ L≤1/16→0≤B→
        (𝔼 G:Graph N d,if good R G then (𝔼 u:Fin N,Vu.DefectActualSingleRootEnergy.energy G ((η:ℂ)*Complex.I) u) else 0)≤
        (d:ℝ)^2*(2*(Vu.DefectActualScalarStarMean.budget N d 1 m h δ η L κ B 0+(512*cₙ*κ^2)*
           (64*(33:ℝ)^4*(B/((N:ℝ)*η))+
             1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))))+
          2*((1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2*(B/((N:ℝ)*η)))+
          (2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True))):=by
  let P:({x:Fin d×Fin d//x.1≠x.2})→ℕ→Prop:=fun pair N=>
    ∀_hG:Nonempty (Graph N d),∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      let R:=logarithmicRadius (c/4) d N
      let l:=logarithmicRadius β d N
      let r:=radius d γ η
      let C:=sourceUniformLawConstant d
      let ε:=error a C d N l (param d η)
      let δ:=err d r η ε
      let m:=center d η
      let h:=g d η
      let L:=loss_j 1 m δ
      let cₙ:ℝ:=Fintype.card (I d)
      let κ:=kappa d L
      let B:=(ε+finiteReferenceConstant d)/factor d
      r≤l→4*l+1≤R→1≤r→0≤δ→((1:ℕ):ℝ)*(‖m⁻¹‖*δ)≤1/2→0≤L→8*cₙ*L≤1→0≤κ→cₙ*κ≤1/8→max δ L≤1/16→0≤B→
        (𝔼 G:Graph N d,𝔼 t:Coordinates G 1,if good R G then Vu.DefectActualStarMomentTransport.trunc
          (observe (state G t).val ((η:ℂ)*Complex.I) (order d pair.1.1) (order d pair.1.2)) else 0)≤
          2*(Vu.DefectActualScalarStarMean.budget N d 1 m h δ η L κ B 0+(512*cₙ*κ^2)*
           (64*(33:ℝ)^4*(B/((N:ℝ)*η))+
             1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))))+
          2*((1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2*(B/((N:ℝ)*η)))+
          (2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True))
  have hs(pair:{x:Fin d×Fin d//x.1≠x.2}):∀ᶠ N:ℕ in atTop,P pair N:=
    Vu.DefectActualNativeObservedMoment.actual d D 1 d a b c β γ hd ha hb hc hc1 hβ hβc (order d) pair.1.1 pair.1.2 pair.2
  filter_upwards [Filter.eventually_all.mpr hs,eventually_ge_atTop 1] with N hN hpos
  intro hG η hη hh R l r C ε δ m h L cₙ κ B hr hR hr1 hδ hsmall hL sm hκ tiny hmax hB
  let M:ℝ:=2*(Vu.DefectActualScalarStarMean.budget N d 1 m h δ η L κ B 0+(512*cₙ*κ^2)*
           (64*(33:ℝ)^4*(B/((N:ℝ)*η))+
             1024*(2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True))))+
          2*((1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2*(B/((N:ℝ)*η)))+
          (2*(2/(N:ℝ)^D)+2*bad N d 1 γ η+Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True))
  have hpair (i k:Fin d) (hik:i≠k):
      (𝔼 G:Graph N d,𝔼 t:Coordinates G 1,if good R G then Vu.DefectActualStarMomentTransport.trunc
          (observe (state G t).val ((η:ℂ)*Complex.I) (0,i) (0,k)) else 0)≤M:=
      hN ⟨(i,k),hik⟩ hG η hη hh hr hR hr1 hδ hsmall hL sm hκ tiny hmax hB
  let i:Fin d:=⟨0,by omega⟩;let k:Fin d:=⟨1,by omega⟩
  have hik:i≠k:=by intro he;have hx:=congrArg Fin.val he;norm_num [i,k] at hx
  have hposM:0≤M:=(Finset.expect_nonneg (fun G _=>Finset.expect_nonneg (fun t _=>by
    split <;> simp [Vu.DefectActualStarMomentTransport.trunc,le_min_iff,sq_nonneg]))).trans (hpair i k hik)
  exact Vu.DefectActualSingleRootEnergy.aggregate R (by omega) (by omega) _ M hposM hpair
#print axioms actual
end Vu.DefectActualNativeRootEnergy
