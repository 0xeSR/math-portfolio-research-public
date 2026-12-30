import scripts.DefectMesoscopicQuadraticCenter
import scripts.DefectActualTraceRankShift
/-! Literal old-edge iid compression, with exact conditional means before
acceptance and a separate exact identity for every actual reverse switch. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectMesoscopicQuadraticCenter
 Vu.DefectMesoscopicInversionTest
namespace Vu.DefectActualMesoscopicCompression
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev Pair (G:Graph N d):=OrientedEdge G×OrientedEdge G
def X (G:Graph N d) (η:ℝ) (s:Pair G):ℂ:=
  1-p G η s.1-p G η s.2+C G η false true s.1 s.2+C G η true false s.1 s.2
def Y (G:Graph N d) (η:ℝ) (s:Pair G):ℂ:=u G η s.1+u G η s.2-2*C G η false false s.1 s.2
def Z (G:Graph N d) (η:ℝ) (s:Pair G):ℂ:=v G η s.1+v G η s.2-2*C G η true true s.1 s.2
def A (N d:ℕ) (η:ℝ) (m:ℂ):ℂ:=1-2*((1+((η:ℂ)*Complex.I)*m)/(d:ℂ))+2*R0 (N:=N) (d:=d) η
def J (N d:ℕ) (η:ℝ) (m:ℂ):ℂ:=2*(m-R0 (N:=N) (d:=d) η)
def D (N d:ℕ) (η:ℝ) (m:ℂ):ℂ:=detₛ (A N d η m) (J N d η m) (J N d η m)
theorem prod_mean {S T:Type*} [Fintype S] [Fintype T] (f:S×T→ℂ):
    (𝔼 s,f s)=𝔼 x,𝔼 y,f (x,y):=by
  simpa only [Finset.univ_product_univ] using Finset.expect_product (Finset.univ:Finset S) (Finset.univ:Finset T) f
theorem means (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η):
    (𝔼 s:Pair G,X G η s)=A N d η (signal G η) ∧
    (𝔼 s:Pair G,Y G η s)=J N d η (signal G η) ∧
    (𝔼 s:Pair G,Z G η s)=J N d η (signal G η):=by
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hp:(𝔼 e:OrientedEdge G,p G η e)=(1+((η:ℂ)*Complex.I)*signal G η)/(d:ℂ):=one_edge_mean G η hN hd hη
  have hu:(𝔼 e:OrientedEdge G,u G η e)=signal G η:=(diag_means G η hd).1
  have hv:(𝔼 e:OrientedEdge G,v G η e)=signal G η:=(diag_means G η hd).2
  have hC(i j:Bool):(𝔼 p:OrientedEdge G,𝔼 q:OrientedEdge G,C G η i j p q)=R0 (N:=N) (d:=d) η:=
    cross_edge_mean G η hN hd hη i j
  constructor
  · rw [prod_mean];simp only [X,A,Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const,hp,hC];ring
  constructor
  · rw [prod_mean];simp only [Y,J,Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const,hu,hC];ring
  · rw [prod_mean];simp only [Z,J,Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const,hv,hC];ring
theorem ratio (s:Proposal N d) (q:Proposal N d→Prop) (η:ℝ) (hη:0<η)
    (h:Admissible s) (hq:q s ∧ q (rawFlip s)):
    graphRatio (switchEquiv N d q) graphOf η s=
      detₛ (X (graphOf s) η ((proposalEquiv N d s).2))
        (Y (graphOf s) η ((proposalEquiv N d s).2)) (Z (graphOf s) η ((proposalEquiv N d s).2)):=by
  rw [graphRatio_accepted_compression s q η hη h hq,actual_switch_det_polynomial];rfl
theorem raw_conditional (G:Graph N d) (η M:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (hM:0≤M)
    (hx:∀s,‖X G η s‖≤M) (hy:∀s,‖Y G η s‖≤M) (hz:∀s,‖Z G η s‖≤M):
    let m:=signal G η;let a:=A N d η m;let b:=J N d η m
    ‖(𝔼 s:Pair G,test (detₛ (X G η s) (Y G η s) (Z G η s)))-test (D N d η m)‖≤
     (1+12*M^2)*(𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) a b b)+3/2*‖D N d η m-1‖^2:=by
  intro m a b
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  obtain ⟨h1,h2,h3⟩:=means G η hN hd hη
  have hmean(f:Pair G→ℂ)(hf:∀s,‖f s‖≤M):‖𝔼 s:Pair G,f s‖≤M:=by
    apply (RCLike.norm_expect_le (K:=ℝ)).trans
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hf s)
  exact Vu.DefectMesoscopicQuadraticCenter.actual _ _ _ a b b M hM h1 h2 h3 hx (by change ‖A N d η (signal G η)‖≤M;rw [←h1];exact hmean _ hx) hy (by change ‖J N d η (signal G η)‖≤M;rw [←h3];exact hmean _ hz)
theorem swap (s:Proposal N d) (q:Proposal N d→Prop) (η:ℝ) (hη:0<η):
    test (graphRatio (switchEquiv N d q) graphOf η (switchEquiv N d q s))=
     -test (graphRatio (switchEquiv N d q) graphOf η s):=by
  rw [graphRatio_reverse _ (restrictedFlip_involutive rawFlip (rawFlip_involutive N d) q),inv _ (graphRatio_nonzero _ _ _ hη _)]
theorem stationary {S:Type*} [Fintype S] (τ:S≃S) (F k:S→ℂ) (hk:∀s,k (τ s)= -k s):
    2*(𝔼 s:S,(F s*k s))=(𝔼 s:S,((F s-F (τ s))*k s)):=by
  have hs:(𝔼 s:S,(F s*k s))= -(𝔼 s:S,(F (τ s)*k s)):=by
    calc
      _=(𝔼 s:S,(F (τ s)*k (τ s))):=(Fintype.expect_equiv τ (fun s=>F (τ s)*k (τ s)) (fun s=>F s*k s) (fun _=>rfl)).symm
      _=_:=by rw [←Finset.expect_neg_distrib];apply Finset.expect_congr rfl;intro s _;rw [hk,mul_neg]
  simp only [sub_mul,Finset.expect_sub_distrib];rw [two_mul,sub_eq_add_neg,←hs]
theorem physical_stationary (q:Proposal N d→Prop) (η:ℝ) (hη:0<η) (F:Proposal N d→ℂ):
    2*(𝔼 s:Proposal N d,(F s*test (graphRatio (switchEquiv N d q) graphOf η s)))=
     𝔼 s:Proposal N d,((F s-F (switchEquiv N d q s))*test (graphRatio (switchEquiv N d q) graphOf η s)):=by
  exact stationary _ F _ (fun s=>swap s q η hη)
#print axioms means
#print axioms ratio
#print axioms raw_conditional
#print axioms physical_stationary
end Vu.DefectActualMesoscopicCompression
