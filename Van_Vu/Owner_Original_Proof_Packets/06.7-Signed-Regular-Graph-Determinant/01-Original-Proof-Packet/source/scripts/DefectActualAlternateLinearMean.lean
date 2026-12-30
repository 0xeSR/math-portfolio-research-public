import scripts.DefectActualBondBudgetAverage
/-! The entire no-cross part of the alternate cavity rational second
jet is the product of two linear old-edge statistics. Its true iid
graphwise expectation is the *square* of the spectral trace deviation;
this avoids any unproved squared-mean hypothesis for deleted edges. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualCappedBondMean Vu.DefectActualOldMarkedCavity
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualConditionalSwitchDrift Vu.DefectActualWeightedCross
 Vu.DefectActualEdgeResolventMoments Vu.DefectKestenMcKayCavityGlue Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualAlternateLinearMean
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def p₀ (d:ℕ) (η:ℝ):ℂ:= -(center d η)*g d η
def coeff (d:ℕ) (η:ℝ):ℂ:=(1-2*p₀ d η)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*center d η
def own (G:Graph N d) (η:ℝ):OrientedEdge G→ℂ:=lin G η (center d η) (p₀ d η)
theorem bare_mean (G:Graph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
    (𝔼 e:OrientedEdge G,own G η e)=coeff d η*(signal G η-center d η):=by
  have hd':0<d:=by omega
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hm:=diag_means G η hd'
  have hp:(𝔼 e:OrientedEdge G,p G η e)=(1+((η:ℂ)*Complex.I)*signal G η)/(d:ℂ):=one_edge_mean G η hN hd' hη
  have ht:=Vu.DefectActualMeanBondInverse.tree_edge d η hη hd
  change p₀ d η=_ at ht
  simp only [own,lin,Finset.expect_add_distrib,←Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const,coeff]
  rw [hp,show (𝔼 e:OrientedEdge G,u G η e)=signal G η from hm.1,show (𝔼 e:OrientedEdge G,v G η e)=signal G η from hm.2,ht]
  ring
theorem pair (G:Graph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
    (𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,own G η e*own G η f)=(coeff d η*(signal G η-center d η))^2:=by
  rw [←Fintype.expect_mul_expect,bare_mean G η hN hd hη,pow_two]
theorem actual (N d R:ℕ) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (h1:η≤1) (F:Graph N d→ℂ) (hF:∀G,‖F G‖≤1):
    ‖𝔼 G:Graph N d,if good R G then F G*(𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,own G η e*own G η f) else 0‖
      ≤25*Vu.DefectActualTraceScaledPoint.energy N d R η:=by
  unfold Vu.DefectActualTraceScaledPoint.energy;rw [Finset.mul_expect]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro G _
  by_cases hg:good R G
  · simp only [if_pos hg,pair G η hN hd hη,norm_mul,norm_pow,mul_pow]
    have hc:‖coeff d η‖≤5:=Vu.DefectActualBondBudgetAverage.coef d η hd hη h1
    apply (mul_le_of_le_one_left (by positivity) (hF G)).trans
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hc 2).trans (by norm_num)) (by positivity)
  · simp only [if_neg hg,norm_zero,mul_zero,le_refl]
#print axioms bare_mean
#print axioms pair
#print axioms actual
end Vu.DefectActualAlternateLinearMean
