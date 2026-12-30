import scripts.DefectActualCompactOldVariance
import scripts.DefectActualCompactPhysicalEnergy
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical Topology
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion
open Vu.DefectActualCappedEdgeMoment Vu.DefectActualUnclippedOldBlock Vu.DefectActualBicyclicFlux
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue
open Vu.DefectActualCompactPhysicalEnergy Vu.DefectActualMesoscopicCompression
set_option maxHeartbeats 1200000
namespace Vu.DefectActualCompactGeometryVariance
theorem cap {N d:ℕ}(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η h:ℝ)(hd:3≤d)(hh:0<h)(hη:h≤η)(i j:I 1)(e:OrientedEdge G):
  cost G η i j e≤(1/h+1)^2:=by
  have hp:=hh.trans_le hη
  have hc:=tree_entry (center d η) (g d η) (center_norm d η hd hp) (Vu.DefectActualOldMarkedCavity.cavity_norm d η hd hp) i j
  unfold cost;rw [Matrix.sub_apply,old,Vu.DefectActualPairedCompletion.comp_apply]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sub_le ..).trans;apply add_le_add _ hc
  exact (Vu.DefectActualSpectralLog.shifted_inverse_entry_bound _ (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) η hp _ _).trans (one_div_le_one_div_of_le hh hη)
theorem old(d:ℕ)(c β h H:ℝ)(hd:3≤d)(hc:0<c)(hc1:c<1)(hb:0<β)(hbc:β≤c/32)(hh:0<h)(hH:h≤H):
 ∃C:ℝ,0≤C ∧ ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph N d),∀η:ℝ,h≤η→η≤H→∀i j:I 1,
 (𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,if good (logarithmicRadius (c/4) d N) G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0)≤C/(N:ℝ):=by
 obtain ⟨C,hC,hV⟩:=Vu.DefectActualCompactOldVariance.actual d c β h H hd hc hc1 hb hbc hh hH
 let k:ℝ:=(1/h+1)^2
 have hk:0≤k:=sq_nonneg _
 refine ⟨C+2*k,by positivity,?_⟩
 have hf:=Vu.DefectActualAtHeightFailure.actual d 1 12 400 c β hd (by norm_num) (by norm_num) hc hc1 hb hbc
 filter_upwards [hV,hf,Vu.DefectActualCompactFixedEnvelope.height d h hd hh,eventually_ge_atTop 1] with N hv hf hx hn
 intro hG η hη hη₁ i j
 let P:=fun G:Vu.DefectUniformGraphEndpoint.RegularGraph N d=>RealSourceLocalLawAt (by omega) 12 (logarithmicRadius β d N) (sourceUniformLawConstant d) (param d η) (G:LocalLaw.RegularGraph N d)
 let Gd:=good (N:=N) (d:=d) (logarithmicRadius (c/4) d N)
 let funₑ:=fun G:Vu.DefectUniformGraphEndpoint.RegularGraph N d=>𝔼 e:OrientedEdge G,cost G η i j e
 have hz:Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)≤(param d η).im:=by
   rw [show (400:ℝ)=(400:ℕ) by norm_num,Real.rpow_natCast]
   exact (div_le_iff₀ (by exact_mod_cast (show 0<N by omega))).mpr (by simpa only [mul_comm] using hx η hη)
 have hm:Vu.DefectActualTwoSidedStarBudget.mass (fun G=>Gd G ∧ ¬P G)≤2/(N:ℝ):=by simpa only [pow_one] using hf hG η (hh.trans_le hη) hz
 have bound(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d):funₑ G≤k:=by
   letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact Nat.mul_pos (by omega) (by omega))
   exact (Finset.expect_le_expect (s:=Finset.univ) (fun e _=>cap G η h hd hh hη i j e)).trans_eq (Fintype.expect_const _)
 have hp(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d):(if Gd G then funₑ G else 0)≤(if Gd G ∧ P G then funₑ G else 0)+k*(if Gd G ∧ ¬P G then (1:ℝ) else 0):=by
   by_cases hg:Gd G <;> by_cases hs:P G <;> simp [hg,hs,bound G]
 have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>hp G)
 simp only [Finset.expect_add_distrib,←Finset.mul_expect] at hw
 have hmain:(𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,if Gd G ∧ P G then funₑ G else 0)≤C/(N:ℝ):=by
   apply le_trans _ (hv hG η hη hη₁ i j)
   apply le_of_eq;apply Finset.expect_congr rfl;intro G _
   simp only [Gd,P,funₑ]
 have hbad:(𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,if Gd G ∧ ¬P G then (1:ℝ) else 0)≤2/(N:ℝ):=by
   apply le_trans _ hm;unfold Vu.DefectActualTwoSidedStarBudget.mass
   apply le_of_eq;apply Finset.expect_congr rfl;intro G _
   by_cases hs:Gd G ∧ ¬P G <;> simp only [hs,if_true,if_false]
 apply hw.trans
 calc _≤C/(N:ℝ)+k*(2/(N:ℝ)):=add_le_add hmain (mul_le_mul_of_nonneg_left hbad hk)
      _=(C+2*k)/(N:ℝ):=by ring
theorem energy(d:ℕ)(c β h H:ℝ)(hd:3≤d)(hc:0<c)(hc1:c<1)(hb:0<β)(hbc:β≤c/32)(hh:0<h)(hH:h≤H):
 ∃C:ℝ,0≤C ∧ ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph N d),∀η:ℝ,h≤η→η≤H→
 (𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,if good (logarithmicRadius (c/4) d N) G then energyAt G η else 0)≤C/(N:ℝ):=by
 obtain ⟨C,hC,hV⟩:=old d c β h H hd hc hc1 hb hbc hh hH
 refine ⟨48*(3*C+(1/h)^2),by positivity,?_⟩
 filter_upwards [hV,eventually_ge_atTop 1] with N hv hn
 intro hg η hη hη₁;letI:=hg
 let Gd:=good (N:=N) (d:=d) (logarithmicRadius (c/4) d N)
 let Cv:=fun (i j:I 1)(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)=>if Gd G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0
 have H0(i j:I 1):(𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,Cv i j G)≤C/(N:ℝ):=hv hg η hη hη₁ i j
 let J:ℝ:=(1/h)^2/(N:ℝ)
 have hp(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d):(if Gd G then energyAt G η else 0)≤48*(Cv (0,false) (0,true) G+Cv (0,false) (0,false) G+Cv (0,true) (0,true) G+J):=by
   by_cases hg:Gd G
   · simpa only [Cv,if_pos hg,K,(costs G η _).1,(costs G η _).2.1,(costs G η _).2.2] using Vu.DefectActualCompactPhysicalEnergy.actual G η h (by omega) (by omega) hh hη
   · simp only [Cv,if_neg hg,add_zero,zero_add];dsimp[J];positivity
 have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>hp G)
 simp only [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const] at hw
 apply hw.trans
 calc _≤48*((C/(N:ℝ)+C/(N:ℝ)+C/(N:ℝ))+J):=mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add (add_le_add (H0 (0,false) (0,true)) (H0 (0,false) (0,false))) (H0 (0,true) (0,true))) J) (by norm_num)
      _=(48*(3*C+(1/h)^2))/(N:ℝ):=by dsimp[J];ring
#print axioms old
#print axioms energy
end Vu.DefectActualCompactGeometryVariance
