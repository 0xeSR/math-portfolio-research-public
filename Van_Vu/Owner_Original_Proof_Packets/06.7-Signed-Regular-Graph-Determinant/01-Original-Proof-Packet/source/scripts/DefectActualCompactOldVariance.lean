import scripts.DefectActualCompactFixedException
import scripts.DefectActualCompactFixedEnvelope
import scripts.DefectActualCompactFixedScores
import scripts.DefectActualNativeTraceWindow
noncomputable section
open LocalLaw Filter
open scoped BigOperators Topology Classical
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualBicyclicFlux Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualFirstRootAverage Vu.DefectActualUniformStarScales
 Vu.DefectActualRegularSwitchLaw Vu.DefectActualPairedEntryCap Vu.DefectActualUnclippedOldBlock
namespace Vu.DefectActualCompactOldVariance
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
set_option maxHeartbeats 1500000 in
theorem actual (d:ℕ) (c β h H:ℝ) (hd:3≤d) (hc:0<c) (hc1:c<1) (hb:0<β) (hbc:β≤c/32) (hh:0<h) (hH:h≤H):
 ∃C:ℝ,0≤C ∧ ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,h≤η→η≤H→∀i j:I 1,
 (𝔼 G:Graph N d,(if good (logarithmicRadius (c/4) d N) G ∧ RealSourceLocalLawAt (by omega) 12 (logarithmicRadius β d N) (sourceUniformLawConstant d) (param d η) (G:LocalLaw.RegularGraph N d) then (𝔼 e:OrientedEdge G,cost G η i j e) else 0))≤C/(N:ℝ):=by
 obtain ⟨t,hts,ht⟩:=((Vu.DefectActualCompactFixedScores.small d H hd (hh.le.trans hH)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0) |>.and (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y)).exists
 obtain ⟨r,hr,henv⟩:=Vu.DefectActualCompactFixedEnvelope.actual d h β t hd hh hb ht
 let A:=Vu.DefectActualCompactFixedException.A d r
 let W:=Vu.DefectActualCompactFixedRate.Cw d H (Vu.DefectActualNativeTraceWindow.B₀ d) (Vu.DefectActualNativeNBInverse.factor d)
 let C:=|W| *(1/h+6+2*|A|)
 refine ⟨C,by dsimp only [C];positivity,?_⟩
 have hv:=Vu.FixedCompactRadius.Vu.DefectActualNativeOldBlockVariance.actual d 4 12 400 c β r hd (by norm_num) (by norm_num) hc hc1 hb hbc
 filter_upwards [hv,henv,Vu.DefectActualCompactFixedException.actual d r c hd hc.le hc1,
   Vu.DefectActualCompactFixedEnvelope.radius d r β hd hb,Vu.DefectActualHYRadiusWindow.eventual_margin d β c hd hb hbc,
   Vu.DefectActualCompactFixedEnvelope.height d h hd hh,eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/h)] with N hvar he hExc hrad hmar hX hN hhN
 intro hG η hη₀ hη₁ i j
 let l:=logarithmicRadius β d N;let R:=logarithmicRadius (c/4) d N
 let ε:=error 12 (sourceUniformLawConstant d) d N l (param d η);let E:=err d r η ε
 let fac:=Vu.DefectActualSourceRescaling.factor d;let B:=(ε+finiteReferenceConstant d)/fac
 let F:=Vu.DefectActualNativeNBInverse.factor d
 let exc:=Vu.DefectActualCompactFixedRate.exc N d 4 R (r:ℝ) η
 have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have hη:0<η:=hh.trans_le hη₀
 have hfac:0<fac:=Vu.DefectActualTreeCavityNormalization.factor_pos d hd
 have hX':Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)≤(param d η).im:=by
   rw [show (400:ℝ)=(400:ℕ) by norm_num,Real.rpow_natCast];exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hX η hη₀)
 obtain ⟨hε,hε1,hE,hEt⟩:=he η hη₀
 have hB:0≤B:=div_nonneg (add_nonneg hε (zero_le_one.trans (finiteReferenceConstant_ge_one d hd))) hfac.le
 have hB1:B≤Vu.DefectActualNativeTraceWindow.B₀ d:=by unfold B Vu.DefectActualNativeTraceWindow.B₀;rw [add_div];exact add_le_add_right hε1 _
 obtain ⟨hL1,hk1,hE1,hm,hL₀,hcL,hκ₀,hck,hmax,hδ,hu,hcF⟩:=Vu.DefectActualCompactFixedScores.conditions d η H E t hd hη hη₁ hE hEt hts
 have hF:0≤F:=by unfold F Vu.DefectActualNativeNBInverse.factor;positivity
 have hNx:1≤(N:ℝ)*η:=((div_le_iff₀ hh).mp hhN).trans (mul_le_mul_of_nonneg_left hη₀ hn.le)
 have hx:normalized N η≤1:=(inv_le_one₀ (mul_pos hn hη)).mpr hNx
 have hbudget:=Vu.DefectActualCompactFixedRate.budget N d 4 R r η H B _ E F hd hη hη₁ hB hB1 hE hE1 hF hx hL₀ hL1 hκ₀ hk1 hδ
 have hv':=hvar hG η hη hX'
 dsimp only [Vu.CompactRadiusTransform.fixed] at hv'
 simp only [Nat.floor_natCast] at hv'
 have hbnd:=hv' hrad hmar hr hE hm hL₀ hcL hκ₀ hck hmax hB hδ hu hcF i j
 apply hbnd.trans hbudget |>.trans
 have hxa:normalized N η≤(1/h)/(N:ℝ):=by
   rw [normalized,mul_inv_rev,div_eq_mul_inv,one_div];exact mul_le_mul_of_nonneg_right (inv_anti₀ hh hη₀) (inv_nonneg.mpr hn.le)
 have hxa':normalized N η+exc≤(1/h+6+2*|A|)/(N:ℝ):=by
   calc _≤(1/h)/(N:ℝ)+(6+2*A)/(N:ℝ):=add_le_add hxa (hExc hG η)
        _≤_:=by rw [←add_div];apply div_le_div_of_nonneg_right _ hn.le;linarith only [le_abs_self A]
 have hpos:0≤normalized N η+exc:=by
   let ba:=Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad N d 1 (r:ℝ) η
   have hb':0≤ba:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
   have ho:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True)
   have hs:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg N d 1 R (fun _=>True)
   change 0≤((N:ℝ)*η)⁻¹+(2*(2/(N:ℝ)^4)+2*ba+_+_)
   positivity
 exact (mul_le_mul (le_abs_self W) hxa' hpos (abs_nonneg _)).trans_eq (by dsimp only [C];ring)
#print axioms actual
end Vu.DefectActualCompactOldVariance
