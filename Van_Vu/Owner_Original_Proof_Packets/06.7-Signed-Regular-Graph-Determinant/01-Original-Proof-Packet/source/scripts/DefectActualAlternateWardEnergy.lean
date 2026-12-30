import scripts.DefectActualAlternateAcceptedRemainder
import scripts.DefectActualCompressionEnergy
import scripts.DefectActualNativeMomentWindow
/-! The exact ten-coordinate norm-square budget is *only* the three
already-controlled original edge errors and the exact transverse Ward
trace. No deleted-entry estimate or cross/own independence is assumed. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualConditionalSwitchDrift Vu.DefectActualWeightedCross
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualAlternateLinearMean Vu.DefectActualConditionalAlternateJet
 Vu.DefectActualAlternateRational Vu.DefectActualCompressionEnergy Vu.DefectActualUnclippedOldBlock
 Vu.DefectActualNativeMomentWindow Vu.DefectActualBicyclicFlux Vu.DefectActualEdgeResolventMoments Vu.DefectActualEdgeWard
 Vu.DefectActualRestrictedTraceTest Vu.DefectActualMesoscopicCompression Vu.DefectActualAlternateCoordinates
namespace Vu.DefectActualAlternateWardEnergy
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
def s (G:Graph N d) (η:ℝ) (e f:Edge G):ℝ:=∑i,‖marks G η (center d η) (p₀ d η) e f i‖^2
def costs (G:Graph N d) (η:ℝ) (e:Edge G):ℝ:=cost G η (0,false) (0,false) e+cost G η (0,true) (0,true) e+cost G η (0,false) (0,true) e
theorem expand (G:Graph N d) (η:ℝ) (e f:Edge G):
    s G η e f=costs G η e+costs G η f+‖C G η false false e f‖^2+‖C G η true true e f‖^2+‖C G η false true e f‖^2+‖C G η true false e f‖^2:=by
  have he:=cost_id G η e;have hf:=cost_id G η f
  simp only [costs,he.1,he.2.1,he.2.2,hf.1,hf.2.1,hf.2.2]
  simp [s,marks,a₀,b₀,j₀,p₀,Fin.sum_univ_succ];ring
theorem energy (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η):
    (𝔼 e:Edge G,𝔼 f:Edge G,s G η e f)=2*(𝔼 e:Edge G,costs G η e)+4*((signal G η).im/((N:ℝ)*η)):=by
  haveI:Nonempty (Edge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hw (i j:Bool):(𝔼 e:Edge G,𝔼 f:Edge G,‖C G η i j e f‖^2)=(signal G η).im/((N:ℝ)*η):=by
    simp only [Complex.sq_norm];exact actual_cross_ward G hd η hη i j
  simp_rw [expand G η];simp only [Finset.expect_add_distrib,Fintype.expect_const,hw];ring
def stat (N d R:ℕ) (η:ℝ) (P:Graph N d→Prop):ℝ:=𝔼 G:Graph N d,if good R G ∧ P G then (𝔼 e:Edge G,𝔼 f:Edge G,s G η e f) else 0
set_option maxHeartbeats 600000 in
theorem average (N d R:ℕ) (η T:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) [Nonempty (Graph N d)] (P:Graph N d→Prop)
    (hT:0≤T) (hb:∀G:Graph N d,good R G ∧ P G → (signal G η).im≤T):
    stat N d R η P≤2*(old N d R η P (0,false) (0,false)+old N d R η P (0,true) (0,true)+old N d R η P (0,false) (0,true))+4*T/((N:ℝ)*η):=by
  let v:=fun (i j:Vu.DefectActualPairedEntryCap.I 1) (G:Graph N d)=>if good R G ∧ P G then (𝔼 e:Edge G,cost G η i j e) else 0
  have hden:0≤(N:ℝ)*η:=mul_nonneg (Nat.cast_nonneg _) hη.le
  have row(G:Graph N d):(if good R G ∧ P G then (𝔼 e:Edge G,𝔼 f:Edge G,s G η e f) else 0)≤
      2*(v (0,false) (0,false) G+v (0,true) (0,true) G+v (0,false) (0,true) G)+4*T/((N:ℝ)*η):=by
    by_cases hg:good R G ∧ P G
    · simp only [if_pos hg,v,energy G η hN hd hη,costs,Finset.expect_add_distrib]
      apply add_le_add_left;rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb G hg) hden) (by norm_num)
    · simp only [if_neg hg,v,zero_add,mul_zero];exact div_nonneg (by positivity) hden
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>row G)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const] at hw
  exact hw
theorem signal_bound (G:Graph N d) (η B:ℝ) (hN:0<N) (hd:0<d) (hb:∀v:Fin N,‖resolvent G η v v‖≤B):
    (signal G η).im≤B:=by
  haveI:Nonempty (Edge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  apply (Complex.im_le_norm _).trans
  rw [←show (𝔼 e:Edge G,u G η e)=signal G η from (diag_means G η hd).1]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans
  rw [←Fintype.expect_const (ι:=Edge G) B]
  exact Finset.expect_le_expect (fun e _=>hb _)
#print axioms expand
#print axioms energy
#print axioms average
#print axioms signal_bound
end Vu.DefectActualAlternateWardEnergy
