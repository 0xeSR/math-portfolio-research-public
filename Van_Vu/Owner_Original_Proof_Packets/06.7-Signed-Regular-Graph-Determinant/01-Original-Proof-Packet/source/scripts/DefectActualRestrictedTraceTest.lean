import scripts.DefectActualCompressionEnergy
import scripts.DefectActualTraceRootCoercivity
import scripts.DefectActualAcceptedDrift
/-! For a literal graph and uniform edge pair, the rejected physical
switch has neutral ratio (hence zero bounded inversion test). Replacing
it by the unrestricted degree-two compression therefore costs just the
rejection probability; the remaining fluctuation is the actual measured
variance, not a pointwise assumption about branches. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectMesoscopicInversionTest
 Vu.DefectActualMesoscopicCompression Vu.DefectActualCompressionEnergy Vu.DefectMesoscopicQuadraticCenter
 Vu.DefectActualDeletedPairComparison Vu.DefectActualUnclippedOldBlock
namespace Vu.DefectActualRestrictedTraceTest
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def mk (G:Graph N d) (s:Pair G):Proposal N d:=(proposalEquiv N d).symm ⟨G,s⟩
def K (q:Proposal N d→Prop) (η:ℝ) (s:Proposal N d):ℂ:=test (graphRatio (switchEquiv N d q) graphOf η s)
def reject (q:Proposal N d→Prop) (G:Graph N d):ℝ:=𝔼 s:Pair G,(if guard q (mk G s) then 0 else 1)
def V (G:Graph N d) (η:ℝ):ℝ:=32*((𝔼 e:OrientedEdge G,cost G η (0,false) (0,true) e)+
  (𝔼 e:OrientedEdge G,cost G η (0,false) (0,false) e)+(𝔼 e:OrientedEdge G,cost G η (0,true) (0,true) e)+3*((signal G η).im/((N:ℝ)*η)))
theorem one:test (1:ℂ)=0:=by apply Complex.ext <;> norm_num [test,den]
theorem fixed (s:Proposal N d) (q:Proposal N d→Prop) (h:¬guard q s):switchEquiv N d q s=s:=by
  change restrictedFlip rawFlip q s=s
  by_cases hh:q s ∧ q (rawFlip s)
  · have hn:¬Admissible s:=fun ha=>h ⟨ha,hh⟩;simp [restrictedFlip,hh,rawFlip,hn]
  · simp [restrictedFlip,hh]
theorem rejected (s:Proposal N d) (q:Proposal N d→Prop) (η:ℝ) (hη:0<η) (h:¬guard q s):K q η s=0:=by
  unfold K;rw [graphRatio_reject _ _ _ hη s (by rw [fixed s q h]),one]
theorem loss (q:Proposal N d→Prop) (G:Graph N d) (η:ℝ) (hη:0<η):
    ‖(𝔼 s:Pair G,K q η (mk G s))-(𝔼 s:Pair G,test (detₛ (X G η s) (Y G η s) (Z G η s)))‖≤reject q G:=by
  rw [←Finset.expect_sub_distrib];apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro s _
  by_cases h:guard q (mk G s)
  · have he:K q η (mk G s)=test (detₛ (X G η s) (Y G η s) (Z G η s)):=by
      rw [K,ratio _ q η hη h.1 h.2]
      rcases s with ⟨⟨a,⟨b,hab⟩⟩,⟨c,⟨e,hce⟩⟩⟩;rfl
    rw [if_pos h,he,sub_self,norm_zero]
  · rw [if_neg h,rejected _ q η hη h,zero_sub,norm_neg];exact cap _
theorem caps (G:Graph N d) (η B:ℝ) (_hB:0≤B) (hr:∀ i j,‖resolvent G η i j‖≤B) (s:Pair G):
    ‖X G η s‖≤1+4*B ∧ ‖Y G η s‖≤1+4*B ∧ ‖Z G η s‖≤1+4*B:=by
  have hc(i j:Bool):‖C G η i j s.1 s.2‖≤B:=hr _ _
  have hp(e:OrientedEdge G):‖p G η e‖≤B:=hr _ _
  have hu(e:OrientedEdge G):‖u G η e‖≤B:=hr _ _
  have hv(e:OrientedEdge G):‖v G η e‖≤B:=hr _ _
  constructor
  · unfold X
    calc
      _≤(‖(1:ℂ)‖+‖p G η s.1‖+‖p G η s.2‖+‖C G η false true s.1 s.2‖+‖C G η true false s.1 s.2‖):=by
        apply (norm_add_le ..).trans;apply add_le_add_right;apply (norm_add_le ..).trans;apply add_le_add_right;apply (norm_sub_le ..).trans;apply add_le_add_right;exact norm_sub_le .. 
      _≤_:=by rw [norm_one];linarith only [hp s.1,hp s.2,hc false true,hc true false]
  have hsum(x y z:ℂ)(hx:‖x‖≤B)(hy:‖y‖≤B)(hz:‖z‖≤B):‖x+y-2*z‖≤1+4*B:=by
    apply (norm_sub_le ..).trans;apply (add_le_add_right (norm_add_le ..) _).trans
    rw [norm_mul,Complex.norm_ofNat];linarith
  exact ⟨hsum _ _ _ (hu _) (hu _) (hc false false),hsum _ _ _ (hv _) (hv _) (hc true true)⟩
theorem conditional (q:Proposal N d→Prop) (G:Graph N d) (η B:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (hB:0≤B)
    (hr:∀i j,‖resolvent G η i j‖≤B):
    ‖(𝔼 s:Pair G,K q η (mk G s))-test (D N d η (signal G η))‖≤
     (1+12*(1+4*B)^2)*V G η+3/2*‖D N d η (signal G η)-1‖^2+reject q G:=by
  let t:=𝔼 s:Pair G,test (detₛ (X G η s) (Y G η s) (Z G η s))
  have hc:=caps G η B hB hr
  have ht:=raw_conditional G η (1+4*B) hN hd hη (by positivity) (fun s=>(hc s).1) (fun s=>(hc s).2.1) (fun s=>(hc s).2.2)
  dsimp only at ht
  have hv:=Vu.DefectActualCompressionEnergy.physical G η hN hd hη
  have h₀:=loss q G η hη
  have h₁:=norm_add_le ((𝔼 s:Pair G,K q η (mk G s))-t) (t-test (D N d η (signal G η)))
  rw [sub_add_sub_cancel] at h₁
  apply h₁.trans
  exact (add_le_add h₀ (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hv (by positivity)) _))).trans_eq (by unfold V;ring)
#print axioms rejected
#print axioms loss
#print axioms caps
#print axioms conditional
end Vu.DefectActualRestrictedTraceTest
