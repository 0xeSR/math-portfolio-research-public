import scripts.DefectActualWeightedCross
import Vu.DefectSwitchingAlgebra
import Mathlib.Tactic
/-! Conditional expectation of the complete rank-two determinant polynomial
on a literal simple regular graph. The expression is averaged *before*
acceptance. The proposal rejection and asymptotic error are separate. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualConditionalSwitchDrift
open Vu.DefectActualWeightedCross Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments
  Vu.DefectActualSimpleSwitchRatio Vu.DefectOrientedCovariance
variable {N d : ℕ} (g : RegularGraph N d)
abbrev Edge:=OrientedEdge g
abbrev B (f : Edge g→Edge g→ℂ) : ℂ:=𝔼 e : Edge g,𝔼 h : Edge g,f e h
abbrev M (f : Edge g→ℂ) : ℂ:=𝔼 e : Edge g,f e
def L (f : Edge g→ℂ) : Edge g→Edge g→ℂ:=fun u _=>f u
def R (f : Edge g→ℂ) : Edge g→Edge g→ℂ:=fun _ v=>f v
def times (s : ℂ) (f : Edge g→Edge g→ℂ) : Edge g→Edge g→ℂ:=fun u v=>s*f u v
def C (η : ℝ) (i j : Bool) : Edge g→Edge g→ℂ:=
  fun p q=>resolvent g η (site g i p) (site g j q)
def p (η : ℝ) (e : Edge g):ℂ:=resolvent g η e.1 e.2.val
def u (η : ℝ) (e : Edge g):ℂ:=resolvent g η e.1 e.1
def v (η : ℝ) (e : Edge g):ℂ:=resolvent g η e.2.val e.2.val
def cavityNumerator (η : ℝ) (e : Edge g):ℂ:=
  (1-p g η e)*p g η e+u g η e*v g η e
def w (η : ℝ) (e : Edge g):ℂ:=1-2*p g η e
def sterm (η : ℝ) (e : Edge g):ℂ:= -p g η e-cavityNumerator g η e

theorem Badd (f h : Edge g→Edge g→ℂ) : B g (f+h)=B g f+B g h := by
  unfold B
  simp only [Pi.add_apply,Finset.expect_add_distrib]
theorem Bsub (f h : Edge g→Edge g→ℂ) : B g (f-h)=B g f-B g h := by
  unfold B
  simp only [Pi.sub_apply,Finset.expect_sub_distrib]
theorem Btimes (s : ℂ) (f : Edge g→Edge g→ℂ) : B g (times g s f)=s*B g f := by
  simp only [B,times,←Finset.mul_expect]
theorem BL [Nonempty (Edge g)] (f : Edge g→ℂ) : B g (L g f)=M g f := by simp only [B,L,M,Fintype.expect_const]
theorem BR [Nonempty (Edge g)] (f : Edge g→ℂ) : B g (R g f)=M g f := by simp only [B,R,M,Fintype.expect_const]
theorem BLR (f h : Edge g→ℂ) : B g (L g f*R g h)=M g f*M g h := by
  exact (Fintype.expect_mul_expect f h).symm
theorem BLC (η : ℝ) (hd : 0<d) (hη : 0<η) (f : Edge g→ℂ) (i j : Bool) :
    B g (L g f*C g η i j)= M g f*R0 (N:=N) (d:=d) η := left_weighted g hd η hη f i j
theorem BRC (η : ℝ) (hd : 0<d) (hη : 0<η) (f : Edge g→ℂ) (i j : Bool) :
    B g (R g f*C g η i j)= M g f*R0 (N:=N) (d:=d) η := right_weighted g hd η hη f i j

def T0 (η : ℝ) : ℂ:=((resolvent g η*resolvent g η).trace)/(N:ℂ)^2
def T2 (η : ℝ) : ℂ:=((kernel g.val d false true*resolvent g η*
    kernel g.val d false true*resolvent g η).trace)/(N:ℂ)^2

theorem kernel_self (i : Bool) : kernel g.val d i i=1 := by
  ext a b
  simp [kernel,Matrix.one_apply]
theorem kernel_reverse : kernel g.val d true false=kernel g.val d false true := by
  ext a b
  simp [kernel]

theorem BCC (η : ℝ) (hd : 0<d) (i i' j j' : Bool) :
    B g (C g η i j*C g η i' j') =
      (kernel g.val d i i'*resolvent g η*kernel g.val d j j'*resolvent g η).trace/(N:ℂ)^2 := by
  apply iid_cross_product_trace g hd
  ext a b
  exact shifted_inverse_symmetric g η b a

/-- Nonconstant part of the bare switch polynomial; taken with replacement
even on repeated endpoints. Whenever the switch is valid, this is D−1. -/
def bare (η : ℝ) (e f : Edge g) : ℂ :=
  (1-p g η e-p g η f+C g η false true e f+C g η true false e f)^2-
  (u g η e+u g η f-2*C g η false false e f)*
  (v g η e+v g η f-2*C g η true true e f)-1

theorem bare_expand (η : ℝ) :
    bare g η = L g (sterm g η)+R g (sterm g η)+
      times g 2 (L g (p g η)*R g (p g η))-
      L g (u g η)*R g (v g η)-L g (v g η)*R g (u g η)+
      L g (w g η)*C g η false true+R g (w g η)*C g η false true+
      L g (w g η)*C g η true false+R g (w g η)*C g η true false+
      times g 2 (L g (u g η)*C g η true true)+times g 2 (R g (u g η)*C g η true true)+
      times g 2 (L g (v g η)*C g η false false)+times g 2 (R g (v g η)*C g η false false)+
      C g η false true*C g η false true+C g η true false*C g η true false+
      times g 2 (C g η false true*C g η true false)-times g 4 (C g η false false*C g η true true) := by
  funext e f
  simp only [bare,sterm,cavityNumerator,w,L,R,times,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem diag_means (η : ℝ) (hd : 0<d) :
    M g (u g η)=signal g η ∧ M g (v g η)=signal g η := by
  constructor
  · exact one_endpoint_C g hd (fun a=>resolvent g η a a) false
  · exact one_endpoint_C g hd (fun a=>resolvent g η a a) true

set_option maxHeartbeats 1400000 in
theorem exact_conditional_drift (η : ℝ) (hd : 0<d) (hN : 0<N) (hη : 0<η) :
    B g (bare g η) =
      (Vu.DefectSwitchingAlgebra.tracePolynomial
        ((1+((η:ℂ)*Complex.I)*signal g η)/(d:ℂ)) (signal g η)-1)/2-
        2*M g (cavityNumerator g η)+4*R0 (N:=N) (d:=d) η+
        8*R0 (N:=N) (d:=d) η*(signal g η-(1+((η:ℂ)*Complex.I)*signal g η)/(d:ℂ))+
        2*(T0 g η-T2 g η) := by
  haveI : Nonempty (Edge g) := Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact Nat.mul_pos hN hd)
  have hM:=diag_means g η hd
  have hp : M g (p g η)=(1+((η:ℂ)*Complex.I)*signal g η)/(d:ℂ) := one_edge_mean g η hN hd hη
  have hs : M g (sterm g η)= -M g (p g η)-M g (cavityNumerator g η) := by
    simp only [M,sterm,Finset.expect_sub_distrib,Finset.expect_neg_distrib]
  have hw : M g (w g η)= 1-2*M g (p g η) := by
    simp only [M,w,Finset.expect_sub_distrib,←Finset.mul_expect,Fintype.expect_const]
  rw [bare_expand]
  simp only [Badd,Bsub,Btimes,BL,BR,BLR,BLC g η hd hη,BRC g η hd hη,BCC g η hd,
    kernel_self,kernel_reverse,Matrix.one_mul,Matrix.mul_one]
  simp only [T0,T2,hs,hw,hM.1,hM.2,hp,Vu.DefectSwitchingAlgebra.tracePolynomial]
  ring

#print axioms bare_expand
#print axioms exact_conditional_drift
end Vu.DefectActualConditionalSwitchDrift
