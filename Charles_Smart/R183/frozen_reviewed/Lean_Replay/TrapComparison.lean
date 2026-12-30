import TrapField
import TrapBarriers
namespace TrapComparison
open Lean.Grind LinearTraps TrapRetention TrapField TrapBarriers
variable {K X:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
def source (L:K):K:=sq (1/(4*L))
def qOf (F:FieldData K X)(k:Nat):K:=((F.dim:K)-1)*F.a k
noncomputable def ratio (E:PowerData K)(q r:K):K:=if r=0 then 1 else shape E q r/r
noncomputable def trapV (J:IntegralData K)(E:PowerData K)(F:FieldData K X)(k:Nat)(L r:K):K:=
 source L*trapW J E (F.dim:K) (F.b k) (qOf F k) (F.R k) r
noncomputable def trapTang (E:PowerData K)(F:FieldData K X)(k:Nat)(L r:K):K:=
 -source L*ratio E (qOf F k) r/((F.dim:K)*F.b k)
noncomputable def trapRad (E:PowerData K)(F:FieldData K X)(k:Nat)(L r:K):K:=
 -source L*prime E (qOf F k) r/((F.dim:K)*F.b k)
def height (E:PowerData K)(F:FieldData K X)(k:Nat)(L:K):K:=
 source L*(F.R k*E.pow (F.R k) (-qOf F k)/(2*(F.dim:K)*F.b k))
noncomputable def negOp (F:FieldData K X)(P:Configuration X)(z x:X)(tang radVal:K):K:=
 -contract F.dim (field F P x) (proj (F.e z x) tang (radVal-tang))
structure LocalComparison (F:FieldData K X)(P:Configuration X)(o:X)(L:K)(U:X→K) where
 SmoothBall:(K→K)→(K→K)→(K→K)→K→Prop
 SmoothRing:(K→K)→(K→K)→(K→K)→K→K→Prop
 nonneg:∀x,F.geom.dist o x<4*L→0≤U x
 ball:∀z R v tang radVal,SmoothBall v tang radVal R→
   (∀x,F.geom.dist z x≤R→F.geom.dist o x<4*L)→
   (∀x,F.geom.dist z x<R→negOp F P z x (tang (F.geom.dist z x)) (radVal (F.geom.dist z x))≤source L)→
   (∀x,F.geom.dist z x=R→v R≤U x)→
   ∀x,F.geom.dist z x≤R→v (F.geom.dist z x)≤U x
 ring:∀z a b v tang radVal,SmoothRing v tang radVal a b→
   (∀x,F.geom.dist z x≤b→F.geom.dist o x<4*L)→
   (∀x,a<F.geom.dist z x→F.geom.dist z x<b→negOp F P z x (tang (F.geom.dist z x)) (radVal (F.geom.dist z x))≤source L)→
   (∀x,F.geom.dist z x=a→v a≤U x)→(∀x,F.geom.dist z x=b→v b≤U x)→
   ∀x,a≤F.geom.dist z x→F.geom.dist z x≤b→v (F.geom.dist z x)≤U x
theorem source_pos (L:K)(hL:0<L):0<source L:=by
 have h:0<1/(4*L):=div_pos _ _ (by grind) (by grind)
 unfold source sq
 exact OrderedRing.mul_pos h h
theorem height_nonneg (E:PowerData K)(F:FieldData K X)(k:Nat)(L:K)(hd:1≤(F.dim:K))(hL:0<L):
 0≤height E F k L:=by
 have hR:=F.Rpos k
 have hP:0<E.pow (F.R k) (-qOf F k):=by rw[E.powExp _ _ hR];exact E.expPos _
 have hN:=OrderedRing.mul_pos hR hP
 have hD:0<2*(F.dim:K)*F.b k:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (F.bpos k)
 have hV:=div_nonneg _ _ (show 0≤F.R k*E.pow (F.R k) (-qOf F k) by grind) hD
 unfold height
 exact OrderedRing.mul_nonneg (show 0≤source L by have:=source_pos L hL;grind) hV
theorem integral_at_end (J:IntegralData K)(f:K→K)(R:K)(hOK:J.OK f R R):J.I f R R=0:=by
 have h:=J.addInterval f R R R (by grind) (by grind) hOK
 grind
theorem trap_operator (E:PowerData K)(F:FieldData K X)(P:Configuration X)(i k:Nat)(L:K)(x:X)
 (hd:1≤(F.dim:K))(hL:0<L)(hik:P.level i=k)(hi:retained F.geom F.R P i)
 (hx:F.geom.dist (P.center i) x≤F.R k):
 negOp F P (P.center i) x (trapTang E F k L (F.geom.dist (P.center i) x))
 (trapRad E F k L (F.geom.dist (P.center i) x))≤source L:=by
 let r:=F.geom.dist (P.center i) x
 have hR:=F.Rpos k
 have hb:=F.bpos k
 have ha:0≤F.a k:=by have:=F.ab k;grind
 have hq:0≤qOf F k:=by unfold qOf;exact OrderedRing.mul_nonneg (by grind) ha
 have ht:=blend_bounds r
 have hIn:inBall F P x i:=⟨hi,by rw[hik];grind⟩
 unfold negOp
 rw[field_on F P i x hIn]
 unfold coefficientAt
 dsimp
 rw[hik]
 change -(contract F.dim (proj (F.e (P.center i) x) (eigenB (F.a k) (F.b k) (F.R k) r)
  (eigenA (F.b k) (F.R k) r-eigenB (F.a k) (F.b k) (F.R k) r))
  (proj (F.e (P.center i) x) (trapTang E F k L r) (trapRad E F k L r-trapTang E F k L r)))≤source L
 rw[radial_contraction _ _ _ _ _ _ (F.unit _ _)]
 unfold eigenA eigenB
 rw[if_pos hx,if_pos hx]
 unfold trapTang trapRad
 let d:K:=(F.dim:K)
 let q:=qOf F k
 have hS:0≤source L:=by have:=source_pos L hL;grind
 have hDen:0<d*F.b k:=OrderedRing.mul_pos (by grind) hb
 have hc:(d*F.b k)*(d*F.b k)⁻¹=1:=Field.mul_inv_cancel (by grind)
 by_cases h0:r=0
 · have hp:prime E q r=1:=by rw[h0];unfold prime;rw[if_pos (by grind)]
   have hy:ratio E q r=1:=by unfold ratio;rw[if_pos h0]
   have hBlend:blend r=0:=by rw[h0];unfold blend;rw[if_pos (by grind)]
   change -(((1-blend r)*F.b k+blend r)*(-source L*prime E q r/(d*F.b k))+
     (d-1)*((1-blend r)*F.b k+blend r*F.a k)*(-source L*ratio E q r/(d*F.b k)))≤source L
   rw[hp,hy,hBlend]
   have he: -(((1-0)*F.b k+0)*(-source L*1/(d*F.b k))+(d-1)*((1-0)*F.b k+0*F.a k)*(-source L*1/(d*F.b k)))=source L*((d*F.b k)*(d*F.b k)⁻¹):=by grind
   rw[he,hc];grind
 · have hr:0<r:=by have:=F.geom.normNonneg (P.center i) x;grind
   have hy:ratio E q r=shape E q r/r:=by unfold ratio;rw[if_neg h0]
   have hp:=prime_bounds E q r hq hr
   have hODE:blend r=0∨prime E q r= -((d-1)*F.a k)*(shape E q r/r):=by
     rcases ht.2.2 with h|h
     · exact Or.inl h
     · right
       have he:=hp.2.2 h
       change prime E q r= -q*(shape E q r/r)
       rw[he]
       grind
   have hB:=trap_interpolation d (F.a k) (F.b k) (blend r) (prime E q r) (shape E q r/r) hd hb ht.1 ht.2.1 hp.2.1 hp.1 hODE
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hB hS
   change -(((1-blend r)*F.b k+blend r)*(-source L*prime E q r/(d*F.b k))+
     (d-1)*((1-blend r)*F.b k+blend r*F.a k)*(-source L*ratio E q r/(d*F.b k)))≤source L
   rw[hy]
   grind

theorem retained_height (J:IntegralData K)(E:PowerData K)(F:FieldData K X)(P:Configuration X)(o:X)
 (L:K)(U:X→K)(C:LocalComparison F P o L U)(k i:Nat)
 (hd:1≤(F.dim:K))(hL:0<L)(hik:P.level i=k)(hi:retained F.geom F.R P i)
 (hR:4≤F.R k)(hRL:2*F.R k≤L)(hz:F.geom.dist o (P.center i)<L/2)
 (hOK:J.OK (shape E (qOf F k)) 0 (F.R k))
 (hSmooth:C.SmoothBall (trapV J E F k L) (trapTang E F k L) (trapRad E F k L) (F.R k)):
 ∀x,F.geom.dist (P.center i) x≤F.R k/2→height E F k L≤U x:=by
 have hBall:∀x,F.geom.dist (P.center i) x≤F.R k→F.geom.dist o x<4*L:=by
   intro x hx
   have hh:=scaled_window F.geom o (P.center i) x (F.R k) L hL (F.Rpos k) hRL hz hx
   grind
 have hBd:∀x,F.geom.dist (P.center i) x=F.R k→trapV J E F k L (F.R k)≤U x:=by
   intro x hx
   have hOK':J.OK (shape E (qOf F k)) (F.R k) (F.R k):=J.restrict _ _ _ _ _ hOK (by grind) (by grind) (by grind)
   have hZ:=integral_at_end J (shape E (qOf F k)) (F.R k) hOK'
   unfold trapV trapW
   rw[hZ]
   have hU:=C.nonneg x (hBall x (by grind))
   grind
 have hCmp:=C.ball (P.center i) (F.R k) (trapV J E F k L) (trapTang E F k L) (trapRad E F k L) hSmooth hBall
   (fun x hx=>trap_operator E F P i k L x hd hL hik hi (by grind)) hBd
 intro x hx
 have hr:=F.geom.normNonneg (P.center i) x
 have hq:0≤qOf F k:=by unfold qOf;exact OrderedRing.mul_nonneg (by grind) (by have:=F.ab k;have:=F.bpos k;grind)
 have hH:=trap_height J E (F.dim:K) (F.b k) (qOf F k) (F.R k) (F.geom.dist (P.center i) x)
   (by grind) (F.bpos k) hq hR hr hx (J.restrict _ _ _ _ _ hOK hr (by grind) (by grind))
 have hB:=OrderedRing.mul_le_mul_of_nonneg_left hH (show 0≤source L by have:=source_pos L hL;grind)
 exact Std.le_trans hB (hCmp x (by grind))
end TrapComparison
#print axioms TrapComparison.trap_operator
#print axioms TrapComparison.retained_height

