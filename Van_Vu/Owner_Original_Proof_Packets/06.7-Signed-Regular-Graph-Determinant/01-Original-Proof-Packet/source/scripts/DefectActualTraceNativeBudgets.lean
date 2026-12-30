import scripts.DefectActualRestrictedTraceTest
import scripts.DefectActualOrdinaryRejection
/-! The three original unclipped edge costs and the ordinary two-sided
rejection flux are the only graph-averaged errors in the trace test. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualMesoscopicCompression Vu.DefectActualRestrictedTraceTest Vu.DefectActualOrdinaryRejection
 Vu.DefectActualBicyclicFlux Vu.DefectActualDeletedPairComparison Vu.DefectActualCompressionEnergy
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualSourceRescaling Vu.DefectActualCappedEdgeMoment Vu.DefectActualUnclippedOldBlock
 Vu.DefectActualTwoSidedStarBudget Vu.DefectActualLocalStarScale Vu.DefectActualPairedEntryCap
namespace Vu.DefectActualTraceNativeBudgets
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem rejection (R:ℕ) (γ η:ℝ) (hN:0<N) (hd:0<d) (P:Graph N d→Prop):
    let Ω:=fun G=>good R G ∧ P G;let q:=admiss R (radius d γ η) P
    (𝔼 G:Graph N d,(if Ω G then reject q G else 0))≤2*mass (fun G=>good R G ∧ ¬P G)+
      2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=by
  intro Ω q
  have hw:=actual_rejection R γ η hN hd P (fun G _=>Ω G) (fun G _ h=>h.1)
  refine Eq.trans_le ?_ hw
  unfold mass
  rw [Vu.DefectActualOrdinaryBoundaryFlux.proposal_real]
  apply Finset.expect_congr rfl;intro G _
  by_cases hp:Ω G
  · rw [if_pos hp,reject,real_prod]
    apply Finset.expect_congr rfl;intro e _;apply Finset.expect_congr rfl;intro f _
    change (if guard q (mk G (e,f)) then 0 else (1:ℝ))=(@ite ℝ (Ω G ∧ ¬guard q (mk G (e,f))) (Classical.propDecidable _) 1 0)
    by_cases h:guard q (mk G (e,f)) <;> simp [h,hp]
  · rw [if_neg hp]
    change 0=(𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,(@ite ℝ (Ω G ∧ ¬guard q (mk G (e,f))) (Classical.propDecidable _) 1 0))
    simp [hp]
theorem variance [Nonempty (Graph N d)] (R l:ℕ) (a C η:ℝ) (hd:3≤d) (hN:0<N) (hη:0<η) (hR:4*l+1≤R) (W:ℝ):
    let ε:=error a C d N l (param d η);let B:=(ε+finiteReferenceConstant d)/factor d
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let Ω:=fun G=>good R G ∧ P G
    0≤B→(∀i j:I 1,(𝔼 G:Graph N d,(if Ω G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0))≤W)→
    (𝔼 G:Graph N d,(if Ω G then V G η else 0))≤32*(3*W+3*(B/((N:ℝ)*η))):=by
  intro ε B P Ω hB hW
  let v:=fun (G:Graph N d) (i j:I 1)=>if Ω G then (𝔼 e:OrientedEdge G,cost G η i j e) else 0
  let b:=B/((N:ℝ)*η)
  have hb:0≤b:=div_nonneg hB (by positivity)
  have hrow(G:Graph N d):(if Ω G then V G η else 0)≤32*(v G (0,false) (0,true)+v G (0,false) (0,false)+v G (0,true) (0,true)+3*b):=by
    by_cases hp:Ω G
    · simp only [V,v,if_pos hp]
      have hs:=Vu.DefectActualGlobalHYCap.signal_le G η B hN (fun i=>literal_global G hd η hη a C l R hR hp.1 hp.2 i i)
      have hh:(signal G η).im/((N:ℝ)*η)≤b:=div_le_div_of_nonneg_right hs (by positivity)
      linarith
    · simp only [v,if_neg hp,zero_add];positivity
  have h:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>hrow G)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const] at h
  have h1:(𝔼 G:Graph N d,v G (0,false) (0,true))≤W:=hW _ _
  have h2:(𝔼 G:Graph N d,v G (0,false) (0,false))≤W:=hW _ _
  have h3:(𝔼 G:Graph N d,v G (0,true) (0,true))≤W:=hW _ _
  change _≤32*(3*W+3*b);linarith
#print axioms rejection
#print axioms variance
end Vu.DefectActualTraceNativeBudgets
