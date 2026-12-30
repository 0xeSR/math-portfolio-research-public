import scripts.DefectAlternateNumeratorJet
import scripts.DefectActualAlternateLinearMean
import scripts.DefectActualCovarianceTraces
/-! Exact conditional expectation of every term in the true old-bond
second jet under two iid base oriented edges. The graphwise expression
contains no marked-edge correlations after conditioning. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualConditionalSwitchDrift Vu.DefectActualCovarianceTraces
 Vu.DefectActualCappedBondMean Vu.DefectActualWeightedCross Vu.DefectActualEdgeResolventMoments Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualConditionalAlternateJet
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def a₀ (G:Graph N d) (η:ℝ) (m:ℂ) (e:Edge G):ℂ:=u G η e-m
def b₀ (G:Graph N d) (η:ℝ) (m:ℂ) (e:Edge G):ℂ:=v G η e-m
def j₀ (G:Graph N d) (η:ℝ) (p:ℂ) (e:Edge G):ℂ:=Vu.DefectActualConditionalSwitchDrift.p G η e-p
def marks (G:Graph N d) (η:ℝ) (m p:ℂ) (e f:Edge G):X:=
   ![a₀ G η m e,b₀ G η m e,j₀ G η p e,a₀ G η m f,b₀ G η m f,j₀ G η p f,
     C G η false false e f,C G η true true e f,C G η false true e f,C G η true false e f]
def h (G:Graph N d) (η:ℝ) (m:ℂ):ℂ:=signal G η-m
def j (G:Graph N d) (η:ℝ) (p:ℂ):ℂ:=(1+((η:ℂ)*Complex.I)*signal G η)/(d:ℂ)-p
def meanLin (G:Graph N d) (η:ℝ) (m p:ℂ):ℂ:=(1-2*p)*j G η p+2*m*h G η m
theorem singles (G:Graph N d) (η:ℝ) (m p:ℂ) (hN:0<N) (hd:0<d) (hη:0<η):
   M G (a₀ G η m)=h G η m ∧ M G (b₀ G η m)=h G η m ∧ M G (j₀ G η p)=j G η p ∧ M G (lin G η m p)=meanLin G η m p:=by
  haveI:Nonempty (Edge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hu:=diag_means G η hd
  have hp:(𝔼 e:Edge G,Vu.DefectActualConditionalSwitchDrift.p G η e)=(1+((η:ℂ)*Complex.I)*signal G η)/(d:ℂ):=one_edge_mean G η hN hd hη
  simp only [M,a₀,b₀,j₀,lin,meanLin,j,h,Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const,
     show (𝔼 e:Edge G,u G η e)=signal G η from hu.1,show (𝔼 e:Edge G,v G η e)=signal G η from hu.2,hp]
  exact ⟨trivial,trivial,trivial,by ring⟩
theorem singleC (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (i j:Bool):
   B G (C G η i j)=R0 (N:=N) (d:=d) η:=by
  haveI:Nonempty (Edge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  simpa only [L,M,Pi.mul_def,one_mul,Fintype.expect_const] using BLC G η hd hη (fun _=>1) i j
def t₀ (G:Graph N d) (η:ℝ):ℂ:=(resolvent G η*resolvent G η).trace/(N:ℂ)^2
def t₁ (G:Graph N d) (η:ℝ):ℂ:=(d:ℂ)⁻¹*((resolvent G η).trace+Z η*(resolvent G η*resolvent G η).trace)/(N:ℂ)^2
def t₂ (G:Graph N d) (η:ℝ):ℂ:=((d:ℂ)⁻¹)^2*((N:ℂ)+2*Z η*(resolvent G η).trace+(Z η)^2*(resolvent G η*resolvent G η).trace)/(N:ℂ)^2
theorem dualC (G:Graph N d) (η:ℝ) (hd:0<d) (hη:0<η) (i k j m:Bool):
    B G (C G η i k*C G η j m)=choose3 i j k m (t₀ G η) (t₁ G η) (t₂ G η):=by
  have hw:=holomorphic_covariance G hd η hη i j k m
  cases i <;> cases j <;> cases k <;> cases m <;> exact hw

set_option maxRecDepth 9000 in
def firstRep (G:Graph N d) (η:ℝ) (m p:ℂ):Edge G→Edge G→ℂ:=
    times G (m) ((C G η false false))+
    times G (m) ((C G η true true))+
    times G ((-m + p - 1)*(m + p - 1)) ((C G η false true))+
    times G (-(-m + p)*(m + p)) ((C G η true false))
set_option maxRecDepth 9000 in
set_option maxHeartbeats 700000 in
theorem first_expand (G:Graph N d) (η:ℝ) (m p:ℂ):(fun e f=>n1 m p (marks G η m p e f))=firstRep G η m p:=by
  funext e f;simp [firstRep,marks,n1,n2,d1,l,lin,times,L,R,Pi.add_apply,Pi.mul_apply,a₀,b₀,j₀]
  ring
set_option maxRecDepth 9000 in
set_option maxHeartbeats 700000 in
theorem first (G:Graph N d) (η:ℝ) (m p:ℂ) (hN:0<N) (hd:0<d) (hη:0<η):
    B G (fun e f=>n1 m p (marks G η m p e f))=(1-2*p+2*m)*R0 (N:=N) (d:=d) η:=by
  have hh:=singles G η m p hN hd hη
  rw [first_expand]
  simp only [firstRep,Badd,Btimes,BLR,BLC G η hd hη,BRC G η hd hη,singleC G η hN hd hη,dualC G η hd hη,choose3,if_true,if_false,
    if_neg (show (true:Bool)≠false by decide), if_neg (show (false:Bool)≠true by decide), hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,meanLin]
  ring

set_option maxRecDepth 9000 in
def secondRep (G:Graph N d) (η:ℝ) (m p:ℂ):Edge G→Edge G→ℂ:=
    times G (-1) (L G (lin G η m p)*R G (lin G η m p))+
    times G (1 - p) (L G (a₀ G η m)*(C G η true true))+
    times G (m) (L G (a₀ G η m)*(C G η true false))+
    times G (p) (L G (b₀ G η m)*(C G η false false))+
    times G (-m) (L G (b₀ G η m)*(C G η false true))+
    times G (-m) (L G (j₀ G η p)*(C G η false false))+
    times G (m) (L G (j₀ G η p)*(C G η true true))+
    times G (p - 1) (L G (j₀ G η p)*(C G η false true))+
    times G (-p) (L G (j₀ G η p)*(C G η true false))+
    times G (p) (R G (a₀ G η m)*(C G η true true))+
    times G (-m) (R G (a₀ G η m)*(C G η false true))+
    times G (1 - p) (R G (b₀ G η m)*(C G η false false))+
    times G (m) (R G (b₀ G η m)*(C G η true false))+
    times G (m) (R G (j₀ G η p)*(C G η false false))+
    times G (-m) (R G (j₀ G η p)*(C G η true true))+
    times G (p - 1) (R G (j₀ G η p)*(C G η false true))+
    times G (-p) (R G (j₀ G η p)*(C G η true false))+
    times G (m^2) ((C G η false false)*(C G η false false))+
    times G (2*p^2 - 2*p - 1) ((C G η false false)*(C G η true true))+
    times G (-m*(2*p - 1)) ((C G η false false)*(C G η false true))+
    times G (-m*(2*p - 1)) ((C G η false false)*(C G η true false))+
    times G (m^2) ((C G η true true)*(C G η true true))+
    times G (-m*(2*p - 1)) ((C G η true true)*(C G η false true))+
    times G (-m*(2*p - 1)) ((C G η true true)*(C G η true false))+
    times G (m^2) ((C G η false true)*(C G η false true))+
    times G (2*(p^2 - p + 1)) ((C G η false true)*(C G η true false))+
    times G (m^2) ((C G η true false)*(C G η true false))
set_option maxRecDepth 9000 in
set_option maxHeartbeats 700000 in
theorem second_expand (G:Graph N d) (η:ℝ) (m p:ℂ):(fun e f=>n2 m p (marks G η m p e f))=secondRep G η m p:=by
  funext e f;simp [secondRep,marks,n1,n2,d1,l,lin,times,L,R,Pi.add_apply,Pi.mul_apply,a₀,b₀,j₀]
  ring
set_option maxRecDepth 9000 in
set_option maxHeartbeats 700000 in
theorem second (G:Graph N d) (η:ℝ) (m p:ℂ) (hN:0<N) (hd:0<d) (hη:0<η):
    B G (fun e f=>n2 m p (marks G η m p e f))=-(meanLin G η m p)^2+2*(h G η m-j G η p)*R0 (N:=N) (d:=d) η+4*m^2*t₀ G η+4*m*(1-2*p)*t₁ G η+(1-2*p)^2*t₂ G η:=by
  have hh:=singles G η m p hN hd hη
  rw [second_expand]
  simp only [secondRep,Badd,Btimes,BLR,BLC G η hd hη,BRC G η hd hη,singleC G η hN hd hη,dualC G η hd hη,choose3,if_true,if_false,
    if_neg (show (true:Bool)≠false by decide), if_neg (show (false:Bool)≠true by decide), hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,meanLin]
  ring

set_option maxRecDepth 9000 in
def mixedRep (G:Graph N d) (η:ℝ) (m p:ℂ):Edge G→Edge G→ℂ:=
    times G (-2*m^2) (L G (a₀ G η m)*(C G η false false))+
    times G (-2*m^2) (L G (a₀ G η m)*(C G η true true))+
    times G (-2*m*(-m + p - 1)*(m + p - 1)) (L G (a₀ G η m)*(C G η false true))+
    times G (2*m*(-m + p)*(m + p)) (L G (a₀ G η m)*(C G η true false))+
    times G (-2*m^2) (L G (b₀ G η m)*(C G η false false))+
    times G (-2*m^2) (L G (b₀ G η m)*(C G η true true))+
    times G (-2*m*(-m + p - 1)*(m + p - 1)) (L G (b₀ G η m)*(C G η false true))+
    times G (2*m*(-m + p)*(m + p)) (L G (b₀ G η m)*(C G η true false))+
    times G (2*m*(2*p - 1)) (L G (j₀ G η p)*(C G η false false))+
    times G (2*m*(2*p - 1)) (L G (j₀ G η p)*(C G η true true))+
    times G (2*(2*p - 1)*(-m + p - 1)*(m + p - 1)) (L G (j₀ G η p)*(C G η false true))+
    times G (-2*(-m + p)*(m + p)*(2*p - 1)) (L G (j₀ G η p)*(C G η true false))+
    times G (-2*m^2) (R G (a₀ G η m)*(C G η false false))+
    times G (-2*m^2) (R G (a₀ G η m)*(C G η true true))+
    times G (-2*m*(-m + p - 1)*(m + p - 1)) (R G (a₀ G η m)*(C G η false true))+
    times G (2*m*(-m + p)*(m + p)) (R G (a₀ G η m)*(C G η true false))+
    times G (-2*m^2) (R G (b₀ G η m)*(C G η false false))+
    times G (-2*m^2) (R G (b₀ G η m)*(C G η true true))+
    times G (-2*m*(-m + p - 1)*(m + p - 1)) (R G (b₀ G η m)*(C G η false true))+
    times G (2*m*(-m + p)*(m + p)) (R G (b₀ G η m)*(C G η true false))+
    times G (2*m*(2*p - 1)) (R G (j₀ G η p)*(C G η false false))+
    times G (2*m*(2*p - 1)) (R G (j₀ G η p)*(C G η true true))+
    times G (2*(2*p - 1)*(-m + p - 1)*(m + p - 1)) (R G (j₀ G η p)*(C G η false true))+
    times G (-2*(-m + p)*(m + p)*(2*p - 1)) (R G (j₀ G η p)*(C G η true false))+
    times G (4*m^2) ((C G η false false)*(C G η false false))+
    times G (8*m^2) ((C G η false false)*(C G η true true))+
    times G (2*m*(-2*m^2 + 2*p^2 - 6*p + 3)) ((C G η false false)*(C G η false true))+
    times G (-2*m*(-2*m^2 + 2*p^2 + 2*p - 1)) ((C G η false false)*(C G η true false))+
    times G (4*m^2) ((C G η true true)*(C G η true true))+
    times G (2*m*(-2*m^2 + 2*p^2 - 6*p + 3)) ((C G η true true)*(C G η false true))+
    times G (-2*m*(-2*m^2 + 2*p^2 + 2*p - 1)) ((C G η true true)*(C G η true false))+
    times G (-2*(2*p - 1)*(-m + p - 1)*(m + p - 1)) ((C G η false true)*(C G η false true))+
    times G (2*(2*p - 1)^2) ((C G η false true)*(C G η true false))+
    times G (2*(-m + p)*(m + p)*(2*p - 1)) ((C G η true false)*(C G η true false))
set_option maxRecDepth 9000 in
set_option maxHeartbeats 700000 in
theorem mixed_expand (G:Graph N d) (η:ℝ) (m p:ℂ):(fun e f=>d1 m p (marks G η m p e f)*n1 m p (marks G η m p e f))=mixedRep G η m p:=by
  funext e f;simp [mixedRep,marks,n1,n2,d1,l,lin,times,L,R,Pi.add_apply,Pi.mul_apply,a₀,b₀,j₀]
  ring
set_option maxRecDepth 9000 in
set_option maxHeartbeats 700000 in
theorem mixed (G:Graph N d) (η:ℝ) (m p:ℂ) (hN:0<N) (hd:0<d) (hη:0<η):
    B G (fun e f=>d1 m p (marks G η m p e f)*n1 m p (marks G η m p e f))=-4*meanLin G η m p*(1-2*p+2*m)*R0 (N:=N) (d:=d) η+(8*m^2+2*(1-2*p)^2)*(t₀ G η+t₂ G η)+16*m*(1-2*p)*t₁ G η:=by
  have hh:=singles G η m p hN hd hη
  rw [mixed_expand]
  simp only [mixedRep,Badd,Btimes,BLR,BLC G η hd hη,BRC G η hd hη,singleC G η hN hd hη,dualC G η hd hη,choose3,if_true,if_false,
    if_neg (show (true:Bool)≠false by decide), if_neg (show (false:Bool)≠true by decide), hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,meanLin]
  ring

theorem actual (G:Graph N d) (η:ℝ) (m p:ℂ) (hN:0<N) (hd:0<d) (hη:0<η):
    B G (fun e f=>jet m p 1 (marks G η m p e f))=
      -(meanLin G η m p)^2+((1-2*p+2*m)*(1+4*meanLin G η m p)+2*(h G η m-j G η p))*R0 (N:=N) (d:=d) η-
      (4*m^2+2*(1-2*p)^2)*t₀ G η-12*m*(1-2*p)*t₁ G η-(8*m^2+(1-2*p)^2)*t₂ G η:=by
  have hj:(fun e f=>jet m p 1 (marks G η m p e f))=(fun e f=>n1 m p (marks G η m p e f))+
      ((fun e f=>n2 m p (marks G η m p e f))-(fun e f=>d1 m p (marks G η m p e f)*n1 m p (marks G η m p e f))):=by
    funext e f;simp [jet]
  rw [hj,Badd,Bsub,first G η m p hN hd hη,second G η m p hN hd hη,mixed G η m p hN hd hη]
  ring
#print axioms singles
#print axioms singleC
#print axioms dualC
#print axioms first
#print axioms second
#print axioms mixed
#print axioms actual
end Vu.DefectActualConditionalAlternateJet
