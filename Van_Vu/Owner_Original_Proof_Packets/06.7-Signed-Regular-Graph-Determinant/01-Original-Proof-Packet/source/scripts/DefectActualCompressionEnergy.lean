import scripts.DefectActualMesoscopicCompression
import scripts.DefectActualCappedBondMean
import scripts.DefectActualNativeOldBlockVariance
/-! Second moment of the literal 3-entry old compression needs only
three original one-edge variances and exact independent endpoint Ward.
A centered finite mean, not a conditional independence after switching. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectMesoscopicQuadraticCenter
 Vu.DefectActualMesoscopicCompression Vu.DefectActualCappedBondMean Vu.DefectActualEdgeWard
 Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion Vu.DefectActualCappedEdgeMoment
 Vu.DefectActualUnclippedOldBlock Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualCompressionEnergy
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem four (a b c d:ℂ):‖a+b+c+d‖^2≤4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2):=by
  rw [add_assoc (a+b) c d];apply (pair (a+b) (c+d)).trans;nlinarith only [pair a b,pair c d]
theorem compare {S:Type*} [Fintype S] [Nonempty S] (f:S→ℂ) (μ a:ℂ) (hm:(𝔼 s:S,f s)=μ):
    (𝔼 s:S,‖f s-μ‖^2)≤4*(𝔼 s:S,‖f s-a‖^2):=by
  have h:=jensen (fun s:S=>f s-a)
  simp only [Finset.expect_sub_distrib,Fintype.expect_const,hm] at h
  have hr(s:S):‖f s-μ‖^2≤2*(‖f s-a‖^2+‖μ-a‖^2):=by
    have hh:=pair (f s-a) (-(μ-a));rw [norm_neg] at hh;rw [show f s-μ=(f s-a)+ -(μ-a) by abel];exact hh
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hr s)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const] at hw;linarith
theorem real_prod {S T:Type*} [Fintype S] [Fintype T] (f:S×T→ℝ):
    (𝔼 s,f s)=𝔼 a,𝔼 b,f (a,b):=by simpa only [Finset.univ_product_univ] using Finset.expect_product (Finset.univ:Finset S) (Finset.univ:Finset T) f
theorem cost_id (G:Graph N d) (η:ℝ) (e:OrientedEdge G):
    let m:=center d η;let p₀:= -m*g d η
    cost G η (0,false) (0,true) e=‖p G η e-p₀‖^2 ∧
    cost G η (0,false) (0,false) e=‖u G η e-m‖^2 ∧ cost G η (0,true) (0,true) e=‖v G η e-m‖^2:=by
  intro m p₀
  simp [cost,old,Vu.DefectActualPairedCompletion.comp_apply,Matrix.sub_apply,edgeSite,K₀,Vu.DefectActualPairedEntryCap.J,
    Vu.DefectActualPairedEntryCap.swap,Matrix.one_apply,p,u,v,m,p₀]
set_option maxHeartbeats 800000 in
theorem physical (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η):
    let a:=A N d η (signal G η);let b:=Vu.DefectActualMesoscopicCompression.J N d η (signal G η)
    (𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) a b b)≤32*(
      (𝔼 e:OrientedEdge G,cost G η (0,false) (0,true) e)+(𝔼 e:OrientedEdge G,cost G η (0,false) (0,false) e)+
      (𝔼 e:OrientedEdge G,cost G η (0,true) (0,true) e)+3*((signal G η).im/((N:ℝ)*η))):=by
  intro a b
  let m:=center d η
  let p₀:=-m*g d η
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hG:=means G η hN hd hη
  have h₁:=compare (X G η) a (1-2*p₀) hG.1
  have h₂:=compare (Y G η) b (2*m) hG.2.1
  have h₃:=compare (Z G η) b (2*m) hG.2.2
  let W:=(signal G η).im/((N:ℝ)*η)
  have hw(i j:Bool):(𝔼 s:Pair G,‖C G η i j s.1 s.2‖^2)=W:=by
    rw [real_prod];simp only [Complex.sq_norm];exact actual_cross_ward G hd η hη i j
  have hLR(f:OrientedEdge G→ℝ):((𝔼 s:Pair G,f s.1)=𝔼 e:OrientedEdge G,f e) ∧
      ((𝔼 s:Pair G,f s.2)=𝔼 e:OrientedEdge G,f e):=by
    constructor <;> rw [real_prod] <;> simp only [Fintype.expect_const]
  let P:=fun e=>cost G η (0,false) (0,true) e
  let U:=fun e=>cost G η (0,false) (0,false) e
  let V:=fun e=>cost G η (0,true) (0,true) e
  have row₁(s:Pair G):‖X G η s-(1-2*p₀)‖^2≤4*(P s.1+P s.2+‖C G η false true s.1 s.2‖^2+‖C G η true false s.1 s.2‖^2):=by
    have hi:=four (-(p G η s.1-p₀)) (-(p G η s.2-p₀)) (C G η false true s.1 s.2) (C G η true false s.1 s.2)
    simp only [norm_neg] at hi
    dsimp only [P];rw [(cost_id G η s.1).1,(cost_id G η s.2).1];rw [show X G η s-(1-2*p₀)= -(p G η s.1-p₀)+ -(p G η s.2-p₀)+C G η false true s.1 s.2+C G η true false s.1 s.2 by unfold X;ring];exact hi
  have row₂(s:Pair G):‖Y G η s-2*m‖^2≤4*(U s.1+U s.2+‖C G η false false s.1 s.2‖^2+‖C G η false false s.1 s.2‖^2):=by
    have hi:=four (u G η s.1-m) (u G η s.2-m) (-(C G η false false s.1 s.2)) (-(C G η false false s.1 s.2))
    simp only [norm_neg] at hi
    dsimp only [U];rw [(cost_id G η s.1).2.1,(cost_id G η s.2).2.1];rw [show Y G η s-2*m=(u G η s.1-m)+(u G η s.2-m)+ -(C G η false false s.1 s.2)+ -(C G η false false s.1 s.2) by unfold Y;ring];exact hi
  have row₃(s:Pair G):‖Z G η s-2*m‖^2≤4*(V s.1+V s.2+‖C G η true true s.1 s.2‖^2+‖C G η true true s.1 s.2‖^2):=by
    have hi:=four (v G η s.1-m) (v G η s.2-m) (-(C G η true true s.1 s.2)) (-(C G η true true s.1 s.2))
    simp only [norm_neg] at hi
    dsimp only [V];rw [(cost_id G η s.1).2.2,(cost_id G η s.2).2.2];rw [show Z G η s-2*m=(v G η s.1-m)+(v G η s.2-m)+ -(C G η true true s.1 s.2)+ -(C G η true true s.1 s.2) by unfold Z;ring];exact hi
  have a₁:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>row₁ s)
  have a₂:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>row₂ s)
  have a₃:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>row₃ s)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib,(hLR P).1,(hLR P).2,(hLR U).1,(hLR U).2,(hLR V).1,(hLR V).2,hw] at a₁ a₂ a₃
  change _≤32*((𝔼 e:OrientedEdge G,P e)+(𝔼 e:OrientedEdge G,U e)+(𝔼 e:OrientedEdge G,V e)+3*W)
  simp only [energy,Finset.expect_add_distrib];linarith only [h₁,h₂,h₃,a₁,a₂,a₃]
#print axioms four
#print axioms compare
#print axioms cost_id
#print axioms physical
end Vu.DefectActualCompressionEnergy
