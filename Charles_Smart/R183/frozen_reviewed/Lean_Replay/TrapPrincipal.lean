import TrapComparison
namespace TrapPrincipal
open Lean.Grind LinearTraps TrapRetention TrapField TrapBarriers TrapComparison
variable {K X Ω:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def annulusC (E:RadialPower K)(M R L D r:K):K:=
 M*D*E.pow r (-D-2)/(E.pow (R/2) (-D)-E.pow L (-D))
def annulusTang (E:RadialPower K)(M R L D r:K):K:= -annulusC E M R L D r
def annulusRad (E:RadialPower K)(M R L D r:K):K:= (D+1)*annulusC E M R L D r
theorem height_pos (E:PowerData K)(F:FieldData K X)(k:Nat)(L:K)(hd:1≤(F.dim:K))(hL:0<L):
 0<height E F k L:=by
 have hR:=F.Rpos k
 have hP:0<E.pow (F.R k) (-qOf F k):=by rw[E.powExp _ _ hR];exact E.expPos _
 have hN:=OrderedRing.mul_pos hR hP
 have hD:0<2*(F.dim:K)*F.b k:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (F.bpos k)
 unfold height
 exact OrderedRing.mul_pos (source_pos L hL) (div_pos _ _ hN hD)
theorem annulus_operator (E:RadialPower K)(F:FieldData K X)(P:Configuration X)(o:X)(i k:Nat)
 (L M D β:K)(x:X)(hd:1≤(F.dim:K))(hL:0<L)(hM:0<M)
 (hD:1≤D)(hβ:0<β)(hβ1:β≤1)(hDB:(F.dim:K)≤D*β)
 (hik:P.level i=k)(hi:retained F.geom F.R P i)
 (hR:6≤F.R k)(_hRL:2*F.R k≤L)
 (hIso:∀j,P.active j→j≠i→k≤P.level j→4*L+2*F.R (P.level j)<F.geom.dist o (P.center j))
 (hLower:∀j,j<k→β≤F.b j)
 (hz:F.geom.dist o (P.center i)<L/2)(hx:F.R k/2<F.geom.dist (P.center i) x)
 (hx2:F.geom.dist (P.center i) x<L):
 negOp F P (P.center i) x
 (annulusTang E M (F.R k) L D (F.geom.dist (P.center i) x))
 (annulusRad E M (F.R k) L D (F.geom.dist (P.center i) x))≤source L:=by
 let r:=F.geom.dist (P.center i) x
 let c:=annulusC E M (F.R k) L D r
 have hC:0<c:=by
   unfold c annulusC
   have hN:=OrderedRing.mul_pos (OrderedRing.mul_pos hM (show 0<D by grind)) (E.pos r (-D-2) (by grind))
   have hDen:=E.strictDec (-D) (F.R k/2) L (by grind) (by grind) (by grind)
   exact div_pos _ _ hN (by grind)
 have hDom:=annulus_region F.geom o (P.center i) x L hL hz (by grind)
 have hType:=isolated_annulus_rad F P o i k L β x hik hi hIso (by grind) hDom hβ1 hLower
 have hOp:=annulus_hessian_nonneg F.dim (field F P x) (F.e (P.center i) x) D c (F.dim:K) β
   (by grind) hC (field_trace F P x hd) hβ hDB hType hβ1
 unfold negOp annulusTang annulusRad
 change -(contract F.dim (field F P x) (proj (F.e (P.center i) x) (-c) ((D+1)*c-(-c))))≤source L
 have hEq:(D+1)*c-(-c)=c*(D+2):=by grind
 rw[hEq]
 have hS:=source_pos L hL
 grind
theorem origin_from_isolation (J:IntegralData K)(E:RadialPower K)(F:FieldData K X)(P:Configuration X)(o:X)
 (L:K)(U:X→K)(C:LocalComparison F P o L U)(k i:Nat)(D β:K)
 (hd:1≤(F.dim:K))(hL:0<L)(hik:P.level i=k)(hi:retained F.geom F.R P i)
 (hR:6≤F.R k)(hRL:2*F.R k≤L)
 (hz1:L/4<F.geom.dist o (P.center i))(hz2:F.geom.dist o (P.center i)<L/2)
 (hIso:∀j,P.active j→j≠i→k≤P.level j→4*L+2*F.R (P.level j)<F.geom.dist o (P.center j))
 (hD:1≤D)(hβ:0<β)(hβ1:β≤1)(hDB:(F.dim:K)≤D*β)(hLower:∀j,j<k→β≤F.b j)
 (hOK:J.OK (shape E.toPowerData (qOf F k)) 0 (F.R k))
 (hSmooth:C.SmoothBall (trapV J E.toPowerData F k L) (trapTang E.toPowerData F k L) (trapRad E.toPowerData F k L) (F.R k))
 (hRing:C.SmoothRing (annulusZ E (height E.toPowerData F k L) (F.R k) L D)
   (annulusTang E (height E.toPowerData F k L) (F.R k) L D)
   (annulusRad E (height E.toPowerData F k L) (F.R k) L D) (F.R k/2) L):
 height E.toPowerData F k L/2*E.pow (F.R k/L) D≤U o:=by
 let M:=height E.toPowerData F k L
 have hM:0<M:=height_pos _ _ _ _ hd hL
 have hH:=retained_height J E.toPowerData F P o L U C k i hd hL hik hi (by grind) hRL hz2 hOK hSmooth
 have hBd:=annulus_boundary E M (F.R k) L D (F.Rpos k) (by grind) (by grind)
 have hDom:∀x,F.geom.dist (P.center i) x≤L→F.geom.dist o x<4*L:=fun x hx=>annulus_region _ _ _ _ _ hL hz2 hx
 have hComp:=C.ring (P.center i) (F.R k/2) L (annulusZ E M (F.R k) L D)
    (annulusTang E M (F.R k) L D) (annulusRad E M (F.R k) L D) hRing hDom
    (fun x hx hx2=>annulus_operator E F P o i k L M D β x hd hL hM hD hβ hβ1 hDB hik hi hR hRL hIso hLower hz2 hx hx2)
    (fun x hx=>by rw[hBd.1];exact hH x (by grind))
    (fun x hx=>by rw[hBd.2];exact C.nonneg x (hDom x (by grind)))
 have hS:=F.geom.sym (P.center i) o
 have hRad:F.R k/2≤F.geom.dist (P.center i) o:=by grind
 have hUpper:F.geom.dist (P.center i) o≤L/2:=by grind
 have hTrans:=annulus_transfer E M (F.R k) L D (F.geom.dist (P.center i) o) (by grind) (F.Rpos k) (by grind) hRad hUpper hD
 exact Std.le_trans hTrans (hComp o hRad (by grind))

def Diverges (u:Nat→K):Prop:=∀c:K,eventually (fun k=>c<u k)
def UnboundedOften (u:Nat→K):Prop:=∀c:K, often (fun k=>c<u k)
theorem ae_sup_diverges (J:IntegralData K)(E:PowerData K)(F:FieldData K X)(P:Ω→Configuration X)
 (o:X)(L:Nat→K)(U:Ω→Nat→X→K)(A:ProbabilityData K Ω)
 (C:∀ω k,LocalComparison F (P ω) o (L k) (U ω k))
 (hd:1≤(F.dim:K))(hL:∀k,0<L k)(hR:∀k,4≤F.R k)(hSmall:∀k,2*F.R k≤L k)
 (hOK:∀k,J.OK (shape E (qOf F k)) 0 (F.R k))
 (hSmooth:∀ω k,(C ω k).SmoothBall (trapV J E F k (L k)) (trapTang E F k (L k)) (trapRad E F k (L k)) (F.R k))
 (hNo:∃B:K,∀n,sumN n (fun k=>A.prob (fun ω=>noCenter F.geom (P ω) o (L k) k))≤B)
 (hBad:∃B:K,∀n,sumN n (fun k=>A.prob (fun ω=>spoiled F.geom F.R (P ω) o (L k) k))≤B)
 (hGrowth:Diverges (fun k=>height E F k (L k))):
 A.AE (fun ω=>∀b:K,eventually (fun k=>∃x,F.geom.dist o x<2*L k∧b<U ω k x)):=by
 have h:=ae_retained F.geom F.R L P o A hNo hBad
 apply A.aeMono _ _ _ h
 intro ω hω b
 obtain ⟨N,hN⟩:=eventually_and _ _ hω (hGrowth b)
 refine ⟨N,?_⟩
 intro k hk
 obtain ⟨i,hi,hRet⟩:=(hN k hk).1
 have hH:=retained_height J E F (P ω) o (L k) (U ω k) (C ω k) k i hd (hL k) hi.2.1 hRet (hR k) (hSmall k) hi.2.2 (hOK k) (hSmooth ω k)
 have hD:=F.geom.zero ((P ω).center i)
 have hVal:=hH ((P ω).center i) (by have:=F.Rpos k;grind)
 refine ⟨(P ω).center i,?_,?_⟩
 · have hh:=hi.2.2;grind
 · exact Std.lt_of_lt_of_le (hN k hk).2 hVal
theorem ae_origin_unbounded (J:IntegralData K)(E:RadialPower K)(F:FieldData K X)(P:Ω→Configuration X)
 (o:X)(L D β:Nat→K)(U:Ω→Nat→X→K)(A:ProbabilityData K Ω)
 (C:∀ω k,LocalComparison F (P ω) o (L k) (U ω k))
 (hd:1≤(F.dim:K))(hL:∀k,0<L k)(hR:∀k,6≤F.R k)(hSmall:∀k,2*F.R k≤L k)
 (hD:∀k,1≤D k)(hβ:∀k,0<β k)(hβ1:∀k,β k≤1)(hDB:∀k,(F.dim:K)≤D k*β k)(hLower:∀j k,j<k→β k≤F.b j)
 (hOK:∀k,J.OK (shape E.toPowerData (qOf F k)) 0 (F.R k))
 (hSmooth:∀ω k,(C ω k).SmoothBall (trapV J E.toPowerData F k (L k)) (trapTang E.toPowerData F k (L k)) (trapRad E.toPowerData F k (L k)) (F.R k))
 (hRing:∀ω k,(C ω k).SmoothRing (annulusZ E (height E.toPowerData F k (L k)) (F.R k) (L k) (D k))
   (annulusTang E (height E.toPowerData F k (L k)) (F.R k) (L k) (D k))
   (annulusRad E (height E.toPowerData F k (L k)) (F.R k) (L k) (D k)) (F.R k/2) (L k))
 (hInd:A.independent (fun k ω=>good F.geom (P ω) o (L k) k))
 (hGood:∃c:K,0<c∧∀k,c≤A.prob (fun ω=>good F.geom (P ω) o (L k) k))
 (hHigher:∃B:K,∀n,sumN n (fun k=>A.prob (fun ω=>¬noHigher F.geom F.R (P ω) o (L k) k))≤B)
 (hGrowth:Diverges (fun k=>height E.toPowerData F k (L k)/2*E.pow (F.R k/L k) (D k))):
 A.AE (fun ω=>UnboundedOften (fun k=>U ω k o)):=by
 have h:=ae_isolated F.geom F.R L P o A hL F.Rpos hSmall hInd hGood hHigher
 apply A.aeMono _ _ _ h
 intro ω hω b
 have hBoth:=often_and _ _ hω (hGrowth b)
 intro n
 obtain ⟨k,hk,hIso,hB⟩:=hBoth n
 obtain ⟨i,hik,hRet,hz1,hz2,hSep⟩:=hIso
 have hV:=origin_from_isolation J E F (P ω) o (L k) (U ω k) (C ω k) k i (D k) (β k)
   hd (hL k) hik hRet (hR k) (hSmall k) hz1 hz2 hSep (hD k) (hβ k) (hβ1 k) (hDB k)
   (fun j hj=>hLower j k hj) (hOK k) (hSmooth ω k) (hRing ω k)
 exact ⟨k,hk,Std.lt_of_lt_of_le hB hV⟩
end TrapPrincipal
#print axioms TrapPrincipal.origin_from_isolation
#print axioms TrapPrincipal.ae_sup_diverges
#print axioms TrapPrincipal.ae_origin_unbounded

